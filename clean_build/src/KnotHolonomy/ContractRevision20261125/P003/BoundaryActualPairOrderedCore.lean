import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryPairOrderedJets

/-! Literal rank-zero and rank-one projections of the exact actual-S I01
scalar/covector core. Every slot uses the SAME actual colour isometry and
inverse chart derivative; no adjoint Lie or orientation package is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPairOrderedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace CompatibleCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualTransport BoundaryActualCore
open BoundaryPairOrderedJets (scalarProjection covectorProjection orderedPair orderedPair_injective)

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := BoundaryActualTransport.Fiber
abbrev Rank (q : ℕ) := NativeOrdered 3 q HilbertSU2

def orderedTransport (q : ℕ) (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) : Rank q →L[ℝ] Rank q :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => E3) HilbertSU2 HilbertSU2
      G.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin q => D.symm.toContinuousLinearMap))

@[simp] theorem orderedTransport_apply (q : ℕ) (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (T : Rank q) (v : Fin q → E3) :
    orderedTransport q G D T v = G (T (fun j => D.symm (v j))) := rfl

theorem scalarProjection_transport (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    scalarProjection (pairTransport G D u) = orderedTransport 0 G D (scalarProjection u) := by
  ext v
  rfl

theorem covectorProjection_transport (G : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    covectorProjection (pairTransport G D u) = orderedTransport 1 G D (covectorProjection u) := by
  ext v
  rfl

def rankTransport (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (q : ℕ) : NativeLinearTransport (atlas S hS side) (fun _ => Rank q) where
  deck := fun i => match i with
    | .inl _ => fun g _ => orderedTransport q
        (gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' g)))
        (fullDeck n hS.metric.1.ne' g)
    | .inr _ => fun _ _ => ContinuousLinearMap.id ℝ (Rank q)
  overlap := fun a x => orderedTransport q (overlapColour S hS side a x)
    (arrowDerivative (arrow S hS side a) x)

abbrev OrderedCore (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (q : ℕ) :=
  NativeCompactCore.Core (atlas S hS side) (fun _ => Rank q) (rankTransport S hS side q)

def projectCore (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (q : ℕ) (P : Fiber →L[ℝ] Rank q)
    (hP : ∀ G D u, P (pairTransport G D u) = orderedTransport q G D (P u)) :
    Core S hS side →ₗ[ℝ] OrderedCore S hS side q where
  toFun s := ⟨fun i x => P (s.val i x),by
    constructor
    · intro i
      exact P.contDiff.comp_contDiffOn (s.property.1 i)
    constructor
    · constructor
      · intro i g x hx
        change P (s.val i ((atlas S hS side).deck i g x)) =
          (rankTransport S hS side q).deck i g x (P (s.val i x))
        rw [s.property.2.1.1 i g x hx]
        cases i with
        | inl c => exact hP _ _ _
        | inr p => rfl
      · intro a x hx
        change P (s.val ((atlas S hS side).targetChart a)
          ((atlas S hS side).arrow a x)) = _
        rw [s.property.2.1.2 a x hx]
        exact hP _ _ _
    constructor
    · obtain ⟨L,hL,hSupp⟩ := s.property.2.2.1
      refine ⟨L,hL,?_⟩
      intro i x hx hout
      change P (s.val i x) = 0
      rw [hSupp i x hx hout,map_zero]
    · intro i x hx
      change P (s.val i x) = 0
      rw [s.property.2.2.2 i x hx,map_zero]⟩
  map_add' s t := by
    apply Subtype.ext
    funext i x
    exact P.map_add _ _
  map_smul' r s := by
    apply Subtype.ext
    funext i x
    exact P.map_smul r _

def scalarCore (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    Core S hS side →ₗ[ℝ] OrderedCore S hS side 0 :=
  projectCore S hS side 0 scalarProjection scalarProjection_transport

def covectorCore (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    Core S hS side →ₗ[ℝ] OrderedCore S hS side 1 :=
  projectCore S hS side 1 covectorProjection covectorProjection_transport

@[simp] theorem scalarCore_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (s : Core S hS side)
    (i : (atlas S hS side).Chart) (x : E3) (v : Fin 0 → E3) :
    (scalarCore S hS side s).val i x v = (s.val i x).1 := rfl

@[simp] theorem covectorCore_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (s : Core S hS side)
    (i : (atlas S hS side).Chart) (x : E3) (v : Fin 1 → E3) :
    (covectorCore S hS side s).val i x v = (s.val i x).2 (v 0) := rfl

def splitCore (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    Core S hS side →ₗ[ℝ] (OrderedCore S hS side 0 × OrderedCore S hS side 1) :=
  (scalarCore S hS side).prod (covectorCore S hS side)

theorem splitCore_injective (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) : Injective (splitCore S hS side) := by
  intro s t h
  apply NativeCompactCore.ext
  intro i x
  apply orderedPair_injective
  apply Prod.ext
  · exact congrArg (fun p => p.1.val i x) h
  · exact congrArg (fun p => p.2.val i x) h

#print axioms rankTransport
#print axioms scalarCore
#print axioms covectorCore
#print axioms splitCore_injective

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPairOrderedCore
