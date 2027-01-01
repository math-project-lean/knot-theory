import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryFrameBundle
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryLiftBundle

/-!
Exact remaining actual atlas/model owner: 59 original atlas declarations,
13 original physical-model declarations and one additional AtlasReduction.
Frame74 and Lift88 remain external single owners. Every embedded original body,
guard, option, sign, norm, metric, radius and quantifier is byte-identical.
Anonymous enclosing sections isolate the original file-local scope.
This new owner is UNEXECUTED as a whole. Historical individual SOURCE passes do
not establish this new ownership environment, strict qualification or adoption.
Failed strict96 is not an authority. Full CoverConnection, joint Raw, weighted
transport, ambient fundamental/PD/Q/Euler/signature and full03.06 stay separate.
No native resource ceiling or verification gate is changed by this assembly.
-/


section

/-! Exact original nine unitary-conjugation bodies, separated from the unexecuted
boundary frame instantiation. No replacement norm, physical fiber, or topology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace BigOperators
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointFrame

universe u v w
variable {V : Type u} {W : Type v} {X : Type w}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [CompleteSpace X]

/-- Literal conjugation, on the original Frobenius norm synonyms. -/
def actualFrobeniusConjugationLinear (U : V ≃ₗᵢ[ℂ] W) :
    FrobeniusEnd V ≃ₗ[ℂ] FrobeniusEnd W :=
  ((FrobeniusEnd.operatorLinearEquiv V).trans U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv).trans
    (FrobeniusEnd.operatorLinearEquiv W).symm

theorem actualFrobeniusConjugation_trace (U : V ≃ₗᵢ[ℂ] W) (A : FrobeniusEnd V) :
    LinearMap.trace ℂ W
        ((FrobeniusEnd.toEnd W (actualFrobeniusConjugationLinear U A)).toLinearMap) =
      LinearMap.trace ℂ V ((FrobeniusEnd.toEnd V A).toLinearMap) := by
  change LinearMap.trace ℂ W (U.toLinearEquiv.conj
    ((FrobeniusEnd.toEnd V A).toLinearMap)) = _
  exact LinearMap.trace_conj' _ _

/-- Half-trace Frobenius inner products are invariant under the actual unitary
conjugation; this is not an operator-norm assertion. -/
theorem actualFrobeniusConjugation_inner (U : V ≃ₗᵢ[ℂ] W) (A B : FrobeniusEnd V) :
    inner ℂ (actualFrobeniusConjugationLinear U A)
        (actualFrobeniusConjugationLinear U B) = inner ℂ A B := by
  rw [FrobeniusEnd.inner_eq_trace, FrobeniusEnd.inner_eq_trace]
  congr 1
  have hprod :
      ((U.conjStarAlgEquiv (FrobeniusEnd.toEnd V A)).adjoint.comp
        (U.conjStarAlgEquiv (FrobeniusEnd.toEnd V B))) =
        U.conjStarAlgEquiv
          ((FrobeniusEnd.toEnd V A).adjoint.comp (FrobeniusEnd.toEnd V B)) := by
    change star (U.conjStarAlgEquiv (FrobeniusEnd.toEnd V A)) *
      U.conjStarAlgEquiv (FrobeniusEnd.toEnd V B) =
      U.conjStarAlgEquiv (star (FrobeniusEnd.toEnd V A) * FrobeniusEnd.toEnd V B)
    rw [map_mul, map_star]
  change LinearMap.trace ℂ W
    (((U.conjStarAlgEquiv (FrobeniusEnd.toEnd V A)).adjoint.comp
      (U.conjStarAlgEquiv (FrobeniusEnd.toEnd V B))).toLinearMap) = _
  rw [hprod]
  exact actualFrobeniusConjugation_trace U
    ((FrobeniusEnd.toEnd V A).adjoint.comp (FrobeniusEnd.toEnd V B))

def actualFrobeniusConjugation (U : V ≃ₗᵢ[ℂ] W) :
    FrobeniusEnd V ≃ₗᵢ[ℂ] FrobeniusEnd W :=
  (actualFrobeniusConjugationLinear U).isometryOfInner
    (actualFrobeniusConjugation_inner U)

theorem actualFrobeniusConjugation_mem_adjoint (U : V ≃ₗᵢ[ℂ] W)
    (A : AdjointFiber V) :
    actualFrobeniusConjugationLinear U A.val ∈ adjointSubmodule W := by
  constructor
  · have hA : star (FrobeniusEnd.toEnd V A.val) = -FrobeniusEnd.toEnd V A.val :=
      A.property.1
    change star (U.conjStarAlgEquiv (FrobeniusEnd.toEnd V A.val)) =
      -U.conjStarAlgEquiv (FrobeniusEnd.toEnd V A.val)
    rw [← map_star, hA, map_neg]
  · change LinearMap.trace ℂ W
      ((FrobeniusEnd.toEnd W (actualFrobeniusConjugationLinear U A.val)).toLinearMap) = 0
    rw [actualFrobeniusConjugation_trace]
    exact A.property.2

/-- The actual traceless skew-Hermitian fibers with their original real norm. -/
def actualAdjointConjugation (U : V ≃ₗᵢ[ℂ] W) :
    AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W where
  toFun A := ⟨actualFrobeniusConjugationLinear U A.val,
    actualFrobeniusConjugation_mem_adjoint U A⟩
  invFun A := ⟨actualFrobeniusConjugationLinear U.symm A.val,
    actualFrobeniusConjugation_mem_adjoint U.symm A⟩
  left_inv A := by
    apply Subtype.ext
    change U.conjStarAlgEquiv.symm (U.conjStarAlgEquiv A.val) = A.val
    exact U.conjStarAlgEquiv.symm_apply_apply A.val
  right_inv A := by
    apply Subtype.ext
    change U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm A.val) = A.val
    exact U.conjStarAlgEquiv.apply_symm_apply A.val
  map_add' A B := by
    apply Subtype.ext
    exact (actualFrobeniusConjugationLinear U).map_add _ _
  map_smul' a A := by
    apply Subtype.ext
    exact ((actualFrobeniusConjugationLinear U).restrictScalars ℝ).map_smul _ _
  norm_map' A := (actualFrobeniusConjugation U).norm_map A.val

theorem actualAdjointConjugation_apply (U : V ≃ₗᵢ[ℂ] W)
    (A : AdjointFiber V) (v : W) :
    AdjointFiber.toEnd W (actualAdjointConjugation U A) v =
      U (AdjointFiber.toEnd V A (U.symm v)) := rfl

theorem actualAdjointConjugation_refl :
    actualAdjointConjugation (LinearIsometryEquiv.refl ℂ V) =
      LinearIsometryEquiv.refl ℝ (AdjointFiber V) := by
  apply LinearIsometryEquiv.ext
  intro A
  apply Subtype.ext
  rfl

theorem actualAdjointConjugation_trans (U : V ≃ₗᵢ[ℂ] W) (U' : W ≃ₗᵢ[ℂ] X)
    (A : AdjointFiber V) :
    actualAdjointConjugation (U.trans U') A =
      actualAdjointConjugation U' (actualAdjointConjugation U A) := by
  apply Subtype.ext
  rfl

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointFrame
end
end

section

/-!
Conjugation of the actual traceless skew-Hermitian endomorphisms, with their
original half-trace Frobenius metric.  The construction is then applied to the
same physical B-dependent inverse-gauge frame.  No arbitrary real-space
identification or replacement norm is used.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualBoundaryOffAxisFrame NativeActualBoundaryKillingFrame


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointFrame

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The actual adjoint frame over the entire original off-axis source. -/
def actualBoundaryOffAxisAdjointCoordinates (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) :
    ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
      ≃ₗᵢ[ℝ] AdjointModel :=
  actualAdjointConjugation (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z)

theorem actualBoundaryOffAxisAdjointCoordinates_conjugation (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    AdjointFiber.toEnd _ (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z T) =
      conjugateInFrame E _ (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z) T :=
  rfl

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointFrame
end
end

section

/-!
Regularity of the constructed physical frame on the full original-shaped
OffAxisSource. Both bundle topologies are the original inclusion pullbacks;
their local coordinates are the same actual ambient trivialization.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualSectionNormalSupport NativeActualSectionUnitaryFrame
open NativeActualRelativeAmbientSection NativeActualRelativeNormalReduction
open NativeActualSectionUnitaryFrameRegularity
open NativeActualBoundaryOffAxisFrame NativeActualBoundaryKillingFrame


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryFrameRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

def actualBoundaryOffAxisDomain (s : Surface d) : TopologicalSpace.Opens (Model 4) :=
  ⟨ASDAdjoint.OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s),
    actualOffAxisSource_isOpen G nu _⟩

theorem actualOffAxisCoverPoint_contMDiff (C : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := G) nu C, actualOffAxisSource_isOpen G nu C⟩
    ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞
      (fun z : U => ASDAdjoint.coverPoint nu C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := G) nu C, actualOffAxisSource_isOpen G nu C⟩
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen
    (fun z : U => ASDAdjoint.coverPoint nu C z)).mp
  intro z
  exact (uniformizingMap_contMDiffAt G nu C z.property.1
    (actualOffAxisSource_normal_ne_zero G nu C z)).comp z
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Model 4)) (U := U) (n := ∞)) z)

theorem actualBoundaryOffAxisNonzeroPoint_contMDiff (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞
      (fun z : actualBoundaryOffAxisDomain G E nu ell B hB s =>
        actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (actualSectionNonzeroDomain G E)
    (fun z : actualBoundaryOffAxisDomain G E nu ell B hB s =>
      actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z)).mp
  exact (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp
    (actualOffAxisCoverPoint_contMDiff G nu (actualBoundaryNormalChart G E nu ell B hB s))

/-- The actual inverse physical frame is smooth into the original bundle over
the original complement, on all off-axis points without an angular cut. -/
theorem actualBoundaryOffAxisUnitaryFrame_total_contMDiff (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : U × SU2Model =>
        (⟨ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1,
          actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s p.1 p.2⟩ :
            TotalSpace SU2Model E.Fiber)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let V := actualSectionNonzeroDomain G E
  letI : TopologicalSpace V :=
    @instTopologicalSpaceSubtype (Ambient d)
      (fun x => x ∈ (V : Set (Ambient d))) inferInstance
  letI : TopologicalSpace (V × SU2Model) :=
    @instTopologicalSpaceProd V SU2Model inferInstance inferInstance
  let inc : C(V, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := V) (HB := Model 4)
    (F := SU2Model) (E := ((inc : V → Ambient d) *ᵖ E.AmbientFiber))
  have hbase := actualBoundaryOffAxisNonzeroPoint_contMDiff G E nu ell B hB s
  have hf : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : U × SU2Model =>
        (⟨actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s p.1,
          actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s p.1 p.2⟩ :
          TotalSpace SU2Model ((inc : V → Ambient d) *ᵖ E.AmbientFiber))) :=
    (actualRelativeUnitaryFrame_total_contMDiff G E).comp
      ((hbase.comp contMDiff_fst).prodMk contMDiff_snd)
  change ∀ p : U × SU2Model,
    ContMDiffAt ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q : U × SU2Model =>
        (⟨ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) q.1,
          actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s q.1 q.2⟩ :
            TotalSpace SU2Model E.Fiber)) p
  intro p
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(actualOffAxisCoverPoint_contMDiff G nu
    (actualBoundaryNormalChart G E nu ell B hB s)).contMDiffAt.comp p contMDiffAt_fst, ?_⟩
  exact (Bundle.contMDiffAt_totalSpace.mp (hf p)).2

/-- Evaluation of every original smooth section in the same actual frame.
The smooth-section hypothesis is exactly the original OrbifoldChart field. -/
theorem actualBoundaryOffAxisUnitaryCoordinates_evaluation_contMDiff (s : Surface d)
    (σ : ASDAdjoint.OriginalSection E) (hσ : ASDAdjoint.SmoothOriginalSection E σ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
      (fun z : U => actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z
        (σ (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let V := actualSectionNonzeroDomain G E
  letI : TopologicalSpace V :=
    @instTopologicalSpaceSubtype (Ambient d)
      (fun x => x ∈ (V : Set (Ambient d))) inferInstance
  letI : TopologicalSpace (V × SU2Model) :=
    @instTopologicalSpaceProd V SU2Model inferInstance inferInstance
  let inc : C(V, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := V) (HB := Model 4)
    (F := SU2Model) (E := ((inc : V → Ambient d) *ᵖ E.AmbientFiber))
  have hcover := actualOffAxisCoverPoint_contMDiff G nu
    (actualBoundaryNormalChart G E nu ell B hB s)
  have hsection : ContMDiff 𝓘(ℝ, Model 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun z : U =>
        (⟨actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z,
          σ (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)⟩ :
          TotalSpace SU2Model ((inc : V → Ambient d) *ᵖ E.AmbientFiber))) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨(actualBoundaryOffAxisNonzeroPoint_contMDiff G E nu ell B hB s) z, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace.mp ((hσ.comp hcover) z)).2
  exact ((actualRelativeUnitaryCoordinates_total_contMDiff G E).comp hsection).snd

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryFrameRegularity
end
end

section

/-! The original full SU(2) deck character on the actual half-trace adjoint
fibers, with its group laws and the actual transported physical-fiber law. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualBoundaryOffAxisFrame NativeActualBoundaryKillingFrame
open NativeActualBoundaryAdjointFrame


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldAlgebra

theorem actualDiagonalCircleUnitary_identity :
    actualDiagonalCircleUnitary 1 = LinearIsometryEquiv.refl ℂ SU2Model := by
  apply LinearIsometryEquiv.ext
  intro v
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one]

theorem actualDiagonalCircleUnitary_inverse (c : Circle) :
    (actualDiagonalCircleUnitary c).symm = actualDiagonalCircleUnitary c⁻¹ := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (actualDiagonalCircleUnitary c).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← actualDiagonalCircleUnitary_mul,
    mul_inv_cancel, actualDiagonalCircleUnitary_identity]
  rfl

theorem actualDeckCircle_zero (nu : ℕ) : deckCircle nu 0 = 1 := by
  simp [deckCircle]

theorem actualDeckCircle_add (nu : ℕ) (k l : ℤ) :
    deckCircle nu (k + l) = deckCircle nu k * deckCircle nu l := by
  unfold deckCircle
  rw [← Circle.exp_add]
  congr 1
  push_cast
  ring

theorem actualDeckCircle_neg (nu : ℕ) (k : ℤ) :
    deckCircle nu (-k) = (deckCircle nu k)⁻¹ := by
  unfold deckCircle
  rw [← Circle.exp_neg]
  congr 1
  push_cast
  ring

theorem actualDeckCircle_order (nu : ℕ) (hnu : 0 < nu) :
    deckCircle nu (nu : ℤ) = 1 := by
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu)
  have hangle : 2 * Real.pi * ((nu : ℤ) : ℝ) / (nu : ℝ) = 2 * Real.pi := by
    push_cast
    field_simp [hn]
  rw [deckCircle, hangle]
  simpa using Circle.exp_two_pi_mul_int (1 : ℤ)

/-- The actual deck conjugation, on the original real adjoint model. -/
def actualBoundaryAdjointIsotropy (nu ell : ℕ) (k : ℤ) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualAdjointConjugation (actualDiagonalCircleUnitary ((deckCircle nu k ^ ell)⁻¹))

theorem actualBoundaryAdjointIsotropy_actual (nu ell : ℕ) (k : ℤ)
    (T : AdjointModel) (v : SU2Model) :
    AdjointFiber.toEnd _ (actualBoundaryAdjointIsotropy nu ell k T) v =
      deckUnitaryAction nu ell k
        (AdjointFiber.toEnd _ T (deckUnitaryAction nu ell (-k) v)) := by
  change AdjointFiber.toEnd _
    (actualAdjointConjugation (actualDiagonalCircleUnitary ((deckCircle nu k ^ ell)⁻¹)) T) v = _
  rw [actualAdjointConjugation_apply, actualDiagonalCircleUnitary_inverse,
    actualDiagonalCircleUnitary_deck]
  congr 2
  rw [← actualDiagonalCircleUnitary_deck, actualDeckCircle_neg, inv_pow, inv_inv]

theorem actualBoundaryAdjointIsotropy_zero (nu ell : ℕ) :
    actualBoundaryAdjointIsotropy nu ell 0 = LinearIsometryEquiv.refl ℝ AdjointModel := by
  simp only [actualBoundaryAdjointIsotropy, actualDeckCircle_zero, one_pow, inv_one,
    actualDiagonalCircleUnitary_identity, actualAdjointConjugation_refl]

theorem actualBoundaryAdjointIsotropy_add (nu ell : ℕ) (k l : ℤ)
    (T : AdjointModel) :
    actualBoundaryAdjointIsotropy nu ell (k + l) T =
      actualBoundaryAdjointIsotropy nu ell k (actualBoundaryAdjointIsotropy nu ell l T) := by
  have hc : (deckCircle nu (k + l) ^ ell)⁻¹ =
      (deckCircle nu k ^ ell)⁻¹ * (deckCircle nu l ^ ell)⁻¹ := by
    rw [actualDeckCircle_add, mul_pow, mul_inv_rev, mul_comm]
  have hD : actualDiagonalCircleUnitary ((deckCircle nu (k + l) ^ ell)⁻¹) =
      (actualDiagonalCircleUnitary ((deckCircle nu l ^ ell)⁻¹)).trans
        (actualDiagonalCircleUnitary ((deckCircle nu k ^ ell)⁻¹)) := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [hc, actualDiagonalCircleUnitary_mul]
    rfl
  unfold actualBoundaryAdjointIsotropy
  rw [hD, actualAdjointConjugation_trans]

theorem actualBoundaryAdjointIsotropy_order (nu ell : ℕ) (hnu : 0 < nu)
    (T : AdjointModel) : actualBoundaryAdjointIsotropy nu ell (nu : ℤ) T = T := by
  simp only [actualBoundaryAdjointIsotropy, actualDeckCircle_order nu hnu,
    one_pow, inv_one, actualDiagonalCircleUnitary_identity, actualAdjointConjugation_refl]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G)

/-- Dependent physical-fiber transport is compatible with actual conjugation.
Its coordinate equality is supplied below by the constructed full-SU(2) law. -/
theorem actualAdjointConjugation_transport
    (q r : Complement G) (h : q = r)
    (Uq : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (Ur : E.Fiber r ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ v : E.Fiber q, Ur (h ▸ v) = D (Uq v))
    (T : ASDAdjoint.Fiber E q) :
    actualAdjointConjugation Ur (h ▸ T) =
      actualAdjointConjugation D (actualAdjointConjugation Uq T) := by
  cases h
  have he : Ur = Uq.trans D := by
    apply LinearIsometryEquiv.ext
    exact hU
  rw [he, actualAdjointConjugation_trans]

/-- An explicit transport motive keeps the actual physical-fiber law opaque
when two large concrete B-dependent charts are instantiated. This is only the
preceding proved transport law, with both dependent motives displayed. -/
private theorem actualAdjointConjugation_transport_ndrec
    (q r : Complement G) (h : q = r)
    (Uq : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (Ur : E.Fiber r ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ v : E.Fiber q, Ur (Eq.ndrec (motive := E.Fiber) v h) = D (Uq v))
    (T : ASDAdjoint.Fiber E q) :
    actualAdjointConjugation Ur (Eq.ndrec (motive := ASDAdjoint.Fiber E) T h) =
      actualAdjointConjugation D (actualAdjointConjugation Uq T) := by
  exact actualAdjointConjugation_transport E q r h Uq Ur D hU T

/-- Coordinate wrappers stay explicit in the conclusion; only the small
abstract fiber calculation unfolds conjugation. Both equality premises below
are supplied by actual definitional equalities of the original coordinates. -/
private theorem actualAdjointConjugation_transport_coordinates
    (q r : Complement G) (h : q = r)
    (Uq : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (Ur : E.Fiber r ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (Aq : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] AdjointModel)
    (Ar : ASDAdjoint.Fiber E r ≃ₗᵢ[ℝ] AdjointModel)
    (hAq : Aq = actualAdjointConjugation Uq)
    (hAr : Ar = actualAdjointConjugation Ur)
    (hU : ∀ v : E.Fiber q, Ur (Eq.ndrec (motive := E.Fiber) v h) = D (Uq v))
    (T : ASDAdjoint.Fiber E q) :
    Ar (Eq.ndrec (motive := ASDAdjoint.Fiber E) T h) =
      actualAdjointConjugation D (Aq T) := by
  rw [hAr, hAq]
  exact actualAdjointConjugation_transport_ndrec E q r h Uq Ur D hU T

variable (G) (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private theorem actualBoundaryOffAxisAdjointCoordinates_eq_actual (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) :
    actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z =
      actualAdjointConjugation (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z) := rfl

theorem actualBoundaryOffAxisAdjointCoordinates_deck (s : Surface d) (k : ℤ)
    (z w : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (hw : w.val = deckCoordinates nu k z.val)
    (hbase : coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w =
      coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s w (hbase.symm ▸ T) =
      actualBoundaryAdjointIsotropy nu ell k
        (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z T) := by
  apply actualAdjointConjugation_transport E _ _ hbase.symm
    (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z)
    (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s w)
    (actualDiagonalCircleUnitary ((deckCircle nu k ^ ell)⁻¹))
  intro v
  rw [actualDiagonalCircleUnitary_deck]
  exact actualBoundaryOffAxisKillingCoordinates_deck G E nu ell B hB s k z w hw hbase v

/-- Actual adjoint-fiber transition induced by the same cross-chart normal
rotation and by equality of the same underlying physical fiber. -/
theorem actualBoundaryOffAxisAdjointCoordinates_transition (s t : Surface d) (c : Circle)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (w : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB t))
    (hn : normalProjection w.val =
      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation c
        (normalProjection z.val))
    (hbase : coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) w =
      coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB t w
      (Eq.ndrec (motive := ASDAdjoint.Fiber E) T hbase.symm) =
      actualAdjointConjugation (actualDiagonalCircleUnitary ((c ^ ell)⁻¹))
        (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z T) := by
  have hresult := actualAdjointConjugation_transport_coordinates E
    (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) w) hbase.symm
    (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z)
    (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB t w)
    (actualDiagonalCircleUnitary ((c ^ ell)⁻¹))
    (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z)
    (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB t w)
    (actualBoundaryOffAxisAdjointCoordinates_eq_actual G E nu ell B hB s z)
    (actualBoundaryOffAxisAdjointCoordinates_eq_actual G E nu ell B hB t w)
    (actualBoundaryOffAxisKillingCoordinates_transition G E nu ell B hB s t c z w hn hbase) T
  exact hresult

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldAlgebra
end
end

section

/-!
Actual individual orbifold charts for the B-dependent chart family. Every
OffAxisSource point is retained, the original inverse killing-gauge fixes the
full SU(2) character, and all frame regularity is derived from the constructed
physical frame. Inter-chart local lifts, including the axis, remain a separate
OrbifoldAtlas construction; no atlas or reference-connection completion is
asserted by this file.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualBoundaryOffAxisFrame NativeActualBoundaryKillingFrame
open NativeActualBoundaryAdjointFrame NativeActualBoundaryOrbifoldAlgebra
open NativeActualBoundaryFrameRegularity


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldCharts

theorem actualKillingUnitary_apply (ell : ℕ) (z : E2) (hz : z ≠ 0) (v : SU2Model) :
    actualKillingUnitary ell z v =
      ((normalComplexCLM (radialUnit z) ^ ell)⁻¹ * v 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0 +
        (normalComplexCLM (radialUnit z) ^ ell * v 1) •
          EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  rw [actualKillingUnitary_matrix, killingGauge_coe hz ell]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two, EuclideanSpace.basisFun_apply]

theorem actualKillingUnitary_symm_apply (ell : ℕ) (z : E2) (hz : z ≠ 0) (v : SU2Model) :
    (actualKillingUnitary ell z).symm v =
      (normalComplexCLM (radialUnit z) ^ ell * v 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0 +
        ((normalComplexCLM (radialUnit z) ^ ell)⁻¹ * v 1) •
          EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  rw [actualKillingUnitary, actualDiagonalCircleUnitary_inverse, inv_inv]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one,
      normalPhase_coe hz, EuclideanSpace.basisFun_apply]

theorem actualKillingUnitary_action_contDiffAt (ell : ℕ) (p : E2 × SU2Model)
    (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E2 × SU2Model => actualKillingUnitary ell q.1 q.2) p := by
  have hc := (normalComplexCLM.contDiff.contDiffAt.comp p.1
    (radialUnit_contDiffAt hp)).comp p contDiffAt_fst
  have hpow := hc.pow ell
  have hn : normalComplexCLM (radialUnit p.1) ^ ell ≠ 0 := by
    rw [← normalPhase_coe hp]
    exact pow_ne_zero ell (Circle.coe_ne_zero _)
  have h0 := (contDiffAt_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (i := (0 : Fin 2))).comp
    p (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : E2 × SU2Model → SU2Model) p)
  have h1 := (contDiffAt_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (i := (1 : Fin 2))).comp
    p (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : E2 × SU2Model → SU2Model) p)
  have hf : ContDiffAt ℝ ∞
      (fun q : E2 × SU2Model =>
        ((normalComplexCLM (radialUnit q.1) ^ ell)⁻¹ * q.2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0 +
          (normalComplexCLM (radialUnit q.1) ^ ell * q.2 1) •
            EuclideanSpace.basisFun (Fin 2) ℂ 1) p :=
    (((hpow.inv hn).mul h0).smul contDiffAt_const).add
      ((hpow.mul h1).smul contDiffAt_const)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with q hq
  exact actualKillingUnitary_apply ell q.1 hq q.2

theorem actualKillingUnitary_inverse_action_contDiffAt (ell : ℕ) (p : E2 × SU2Model)
    (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E2 × SU2Model => (actualKillingUnitary ell q.1).symm q.2) p := by
  have hc := (normalComplexCLM.contDiff.contDiffAt.comp p.1
    (radialUnit_contDiffAt hp)).comp p contDiffAt_fst
  have hpow := hc.pow ell
  have hn : normalComplexCLM (radialUnit p.1) ^ ell ≠ 0 := by
    rw [← normalPhase_coe hp]
    exact pow_ne_zero ell (Circle.coe_ne_zero _)
  have h0 := (contDiffAt_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (i := (0 : Fin 2))).comp
    p (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : E2 × SU2Model → SU2Model) p)
  have h1 := (contDiffAt_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (i := (1 : Fin 2))).comp
    p (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : E2 × SU2Model → SU2Model) p)
  have hf : ContDiffAt ℝ ∞
      (fun q : E2 × SU2Model =>
        (normalComplexCLM (radialUnit q.1) ^ ell * q.2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0 +
          ((normalComplexCLM (radialUnit q.1) ^ ell)⁻¹ * q.2 1) •
            EuclideanSpace.basisFun (Fin 2) ℂ 1) p :=
    ((hpow.mul h0).smul contDiffAt_const).add
      (((hpow.inv hn).mul h1).smul contDiffAt_const)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with q hq
  exact actualKillingUnitary_symm_apply ell q.1 hq q.2

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

theorem actualBoundaryOffAxisGaugeAction_contMDiff (s : Surface d) :
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : U × SU2Model => actualKillingUnitary ell (normalProjection p.1.val) p.2) := by
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have hn : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, E2) ∞
      (fun p : U × SU2Model => normalProjection p.1.val) :=
    normalProjection.contDiff.contMDiff.comp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Model 4)) (U := U) (n := ∞)).comp contMDiff_fst)
  have hf : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, E2 × SU2Model) ∞
      (fun p : U × SU2Model => (normalProjection p.1.val, p.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hn.prodMk contMDiff_snd
  change ∀ p : U × SU2Model,
    ContMDiffAt ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun q : U × SU2Model => actualKillingUnitary ell (normalProjection q.1.val) q.2) p
  intro p
  have hg : ContMDiffAt 𝓘(ℝ, E2 × SU2Model) 𝓘(ℝ, SU2Model) ∞
      (fun q : E2 × SU2Model => actualKillingUnitary ell q.1 q.2) (normalProjection p.1.val, p.2) :=
    (actualKillingUnitary_action_contDiffAt ell (normalProjection p.1.val, p.2)
      (actualOffAxisSource_normal_ne_zero G nu _ p.1)).contMDiffAt
  have hcomp := hg.comp_of_eq (hf p) rfl
  exact hcomp

theorem actualBoundaryOffAxisGaugeInverseAction_contMDiff (s : Surface d) :
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : U × SU2Model => (actualKillingUnitary ell (normalProjection p.1.val)).symm p.2) := by
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have hn : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, E2) ∞
      (fun p : U × SU2Model => normalProjection p.1.val) :=
    normalProjection.contDiff.contMDiff.comp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Model 4)) (U := U) (n := ∞)).comp contMDiff_fst)
  have hf : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, E2 × SU2Model) ∞
      (fun p : U × SU2Model => (normalProjection p.1.val, p.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hn.prodMk contMDiff_snd
  change ∀ p : U × SU2Model,
    ContMDiffAt ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun q : U × SU2Model => (actualKillingUnitary ell (normalProjection q.1.val)).symm q.2) p
  intro p
  have hg : ContMDiffAt 𝓘(ℝ, E2 × SU2Model) 𝓘(ℝ, SU2Model) ∞
      (fun q : E2 × SU2Model => (actualKillingUnitary ell q.1).symm q.2) (normalProjection p.1.val, p.2) :=
    (actualKillingUnitary_inverse_action_contDiffAt ell (normalProjection p.1.val, p.2)
      (actualOffAxisSource_normal_ne_zero G nu _ p.1)).contMDiffAt
  have hcomp := hg.comp_of_eq (hf p) rfl
  exact hcomp

/-- Display the already-constructed coordinate composition at one actual
fiber, avoiding expansion of a large smoothness predicate. -/
private theorem actualKillingCoordinates_apply (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.Fiber (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z v =
      actualKillingUnitary ell (normalProjection z.val)
        (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v) := rfl

private theorem actualKillingCoordinates_symm_apply (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (v : SU2Model) :
    (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z).symm v =
      actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z
        ((actualKillingUnitary ell (normalProjection z.val)).symm v) := rfl

theorem actualBoundaryOffAxisKillingFrame_total_contMDiff (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : U × SU2Model =>
        (⟨coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1,
          (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s p.1).symm p.2⟩ :
            TotalSpace SU2Model E.Fiber)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have hin : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : U × SU2Model =>
        (p.1, (actualKillingUnitary ell (normalProjection p.1.val)).symm p.2)) :=
    contMDiff_fst.prodMk (actualBoundaryOffAxisGaugeInverseAction_contMDiff G E nu ell B hB s)
  have hout := (actualBoundaryOffAxisUnitaryFrame_total_contMDiff G E nu ell B hB s).comp hin
  have heq : ∀ p : U × SU2Model,
      (⟨coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1,
        (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s p.1).symm p.2⟩ :
          TotalSpace SU2Model E.Fiber) =
      (⟨coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1,
        actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s p.1
          ((actualKillingUnitary ell (normalProjection p.1.val)).symm p.2)⟩ :
          TotalSpace SU2Model E.Fiber) := by
    intro p
    exact congrArg (fun v : E.Fiber (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1) =>
        (⟨coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) p.1, v⟩ :
          TotalSpace SU2Model E.Fiber))
      (actualKillingCoordinates_symm_apply G E nu ell B hB s p.1 p.2)
  have hresult := hout.congr heq
  exact hresult

theorem actualBoundaryOffAxisKillingCoordinates_evaluation_contMDiff (s : Surface d)
    (σ : OriginalSection E) (hσ : SmoothOriginalSection E σ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualBoundaryOffAxisDomain G E nu ell B hB s
    ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞
      (fun z : U => actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z
        (σ (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have hin : ContMDiff 𝓘(ℝ, Model 4)
      ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
      (fun z : U =>
        (z, actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z
          (σ (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)))) :=
    contMDiff_id.prodMk
      (actualBoundaryOffAxisUnitaryCoordinates_evaluation_contMDiff G E nu ell B hB s σ hσ)
  have hout := (actualBoundaryOffAxisGaugeAction_contMDiff G E nu ell B hB s).comp hin
  apply hout.congr
  intro z
  exact actualKillingCoordinates_apply G E nu ell B hB s z _

/-- A complete individual chart, with every field supplied by the same actual
construction. The original denominator condition is the original input. -/
def actualBoundaryOrbifoldChart (hnu : 0 < nu) (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) (s : Surface d) :
    OrbifoldChart E nu omega where
  chart := actualBoundaryNormalChart G E nu ell B hB s
  positive_order := hnu
  uniformizing_open := actualBoundaryNormalChart_uniformizingSource_isOpen G E nu ell B hB s
  ell := ell
  original_cover_integrality := hintegral
  offAxis_open := actualOffAxisSource_isOpen G nu _
  fiberIsometry := actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s
  unitaryFrame := actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s
  frame_inverse_smooth := actualBoundaryOffAxisKillingFrame_total_contMDiff G E nu ell B hB s
  frame_evaluation_smooth := fun σ hσ =>
    actualBoundaryOffAxisKillingCoordinates_evaluation_contMDiff G E nu ell B hB s σ hσ
  frame_conjugation := actualBoundaryOffAxisAdjointCoordinates_conjugation G E nu ell B hB s
  isotropy := actualBoundaryAdjointIsotropy nu ell
  isotropy_actual := actualBoundaryAdjointIsotropy_actual nu ell
  isotropy_zero := actualBoundaryAdjointIsotropy_zero nu ell
  isotropy_add := actualBoundaryAdjointIsotropy_add nu ell
  isotropy_order := actualBoundaryAdjointIsotropy_order nu ell hnu
  deck_source := actualUniformizingSource_deck G nu hnu _
  deck_base := fun k z _ => actualUniformizingMap_deck G nu hnu _ k z
  deck_fibers := actualBoundaryOffAxisAdjointCoordinates_deck G E nu ell B hB s

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldCharts
end
end

section

/-!
Smoothness of the actual diagonal unitary conjugation on the original adjoint
model. Endomorphism-valued smoothness uses the existing operator-topology
equivalence; the resulting adjoint vectors retain their original half-trace
Frobenius norm. The orthogonal projection is only a smoothness device and is
proved to return the actual already constructed adjoint vector itself.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryKillingFrame NativeActualBoundaryAdjointFrame
open NativeActualBoundaryOrbifoldAlgebra


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointTransitionRegularity

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℂ

/-- The literal projection onto one of the two original standard color axes. -/
def actualStandardColorProjection (i : Fin 2) : SU2Model →L[ℂ] SU2Model :=
  (innerSL ℂ (e i)).smulRight (e i)

theorem actualStandardColorProjection_apply (i : Fin 2) (v : SU2Model) :
    actualStandardColorProjection i v = v i • e i := by
  simp [actualStandardColorProjection, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem actualDiagonalCircleUnitary_clm (c : Circle) :
    (actualDiagonalCircleUnitary c).toContinuousLinearEquiv.toContinuousLinearMap =
      (c : ℂ) • actualStandardColorProjection 0 +
        (c : ℂ)⁻¹ • actualStandardColorProjection 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualStandardColorProjection_apply, actualDiagonalCircleUnitary_zero,
      actualDiagonalCircleUnitary_one, EuclideanSpace.basisFun_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actualDiagonalCircleUnitary_clm_contDiffAt (c : V → Circle) (x : V)
    (hc : ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x) :
    ContDiffAt ℝ ∞ (fun y =>
      (actualDiagonalCircleUnitary (c y)).toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have h : ContDiffAt ℝ ∞ (fun y =>
      (c y : ℂ) • actualStandardColorProjection 0 +
        (c y : ℂ)⁻¹ • actualStandardColorProjection 1) x :=
    (hc.smul_const _).add ((hc.inv (Circle.coe_ne_zero _)).smul_const _)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  exact actualDiagonalCircleUnitary_clm (c y)

/-- The complex-linear operator composition is also smooth over the real
base. No scalar-field change is made to the operators being composed. -/
theorem actualComplexEndComposition_contDiff :
    ContDiff ℝ ∞ (fun p : EndModel × EndModel => p.1.comp p.2) :=
  (isBoundedBilinearMap_comp (𝕜 := ℂ) (E := SU2Model) (F := SU2Model)
    (G := SU2Model)).contDiff.restrict_scalars ℝ

theorem actualAdjointDiagonal_end (c : Circle) (T : AdjointModel) :
    AdjointFiber.toEnd SU2Model
        (actualAdjointConjugation (actualDiagonalCircleUnitary c) T) =
      (actualDiagonalCircleUnitary c).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((AdjointFiber.toEnd SU2Model T).comp
          (actualDiagonalCircleUnitary c).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  exact actualAdjointConjugation_apply (actualDiagonalCircleUnitary c) T v

theorem actualAdjointDiagonal_end_contDiffAt (c : V → Circle) (x : V)
    (hc : ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x) (T : AdjointModel) :
    ContDiffAt ℝ ∞ (fun y => AdjointFiber.toEnd SU2Model
      (actualAdjointConjugation (actualDiagonalCircleUnitary (c y)) T)) x := by
  have hU := actualDiagonalCircleUnitary_clm_contDiffAt c x hc
  have hcinv : ContDiffAt ℝ ∞ (fun y => (((c y)⁻¹ : Circle) : ℂ)) x := by
    simpa only [Circle.coe_inv] using! hc.inv (Circle.coe_ne_zero _)
  have hV : ContDiffAt ℝ ∞ (fun y =>
      (actualDiagonalCircleUnitary (c y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) x := by
    simpa only [actualDiagonalCircleUnitary_inverse] using
      actualDiagonalCircleUnitary_clm_contDiffAt (fun y => (c y)⁻¹) x hcinv
  have hTV := actualComplexEndComposition_contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := AdjointFiber.toEnd SU2Model T)).prodMk hV)
  have h := actualComplexEndComposition_contDiff.contDiffAt.comp x (hU.prodMk hTV)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  exact actualAdjointDiagonal_end (c y) T

/-- Smoothness in the original actual adjoint submodule, retaining its
half-trace metric; projection equals the actual conjugated vector pointwise. -/
theorem actualAdjointDiagonal_contDiffAt (c : V → Circle) (x : V)
    (hc : ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x) (T : AdjointModel) :
    ContDiffAt ℝ ∞ (fun y =>
      actualAdjointConjugation (actualDiagonalCircleUnitary (c y)) T) x := by
  let O : EndModel →L[ℝ] FrobeniusEnd SU2Model :=
    (FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ
  let P : FrobeniusEnd SU2Model →L[ℝ] AdjointModel :=
    (adjointSubmodule SU2Model).orthogonalProjectionOnto
  have h := P.contDiff.contDiffAt.comp x
    (O.contDiff.contDiffAt.comp x (actualAdjointDiagonal_end_contDiffAt c x hc T))
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  change actualAdjointConjugation (actualDiagonalCircleUnitary (c y)) T =
    (adjointSubmodule SU2Model).orthogonalProjectionOnto
      (actualAdjointConjugation (actualDiagonalCircleUnitary (c y)) T).val
  exact ((adjointSubmodule SU2Model).orthogonalProjectionOnto_mem_subspace_eq_self _).symm

theorem actualAdjointDiagonal_inverse (c : Circle) :
    (actualAdjointConjugation (actualDiagonalCircleUnitary c)).symm =
      actualAdjointConjugation (actualDiagonalCircleUnitary c⁻¹) := by
  apply LinearIsometryEquiv.ext
  intro T
  apply Subtype.ext
  change actualFrobeniusConjugationLinear (actualDiagonalCircleUnitary c).symm T.val =
    actualFrobeniusConjugationLinear (actualDiagonalCircleUnitary c⁻¹) T.val
  rw [actualDiagonalCircleUnitary_inverse]

theorem actualAdjointDiagonal_clm_contDiffOn (c : V → Circle) (S : Set V)
    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x) :
    ContDiffOn ℝ ∞ (fun y =>
      (actualAdjointConjugation (actualDiagonalCircleUnitary (c y))).toContinuousLinearEquiv.toContinuousLinearMap) S := by
  apply contDiffOn_clm_apply.mpr
  intro T x hx
  exact (actualAdjointDiagonal_contDiffAt c x (hc x hx) T).contDiffWithinAt

theorem actualAdjointDiagonal_inverse_clm_contDiffOn (c : V → Circle) (S : Set V)
    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x) :
    ContDiffOn ℝ ∞ (fun y =>
      (actualAdjointConjugation (actualDiagonalCircleUnitary (c y))).symm.toContinuousLinearEquiv.toContinuousLinearMap) S := by
  apply contDiffOn_clm_apply.mpr
  intro T x hx
  have hcinv : ContDiffAt ℝ ∞ (fun y => (((c y)⁻¹ : Circle) : ℂ)) x := by
    simpa only [Circle.coe_inv] using! (hc x hx).inv (Circle.coe_ne_zero _)
  change ContDiffWithinAt ℝ ∞
    (fun y => (actualAdjointConjugation (actualDiagonalCircleUnitary (c y))).symm T) S x
  simpa only [actualAdjointDiagonal_inverse] using
    (actualAdjointDiagonal_contDiffAt (fun y => (c y)⁻¹) x hcinv T).contDiffWithinAt

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointTransitionRegularity
end
end

section

/-!
Explicit atlas candidate over the same actual B-dependent chart family.
Every original same-ambient uniformizing pair, including an axis pair, supplies
its actual root lift and the physical adjoint transition. The two unitary
frames at the same physical point cancel, leaving precisely the original
inverse killing-gauge diagonal character. The original cover, whole OffAxis
sources, half-trace norm, and denominator relation are retained.

UNEXECUTED SOURCE: these constructions have not received Lean, strict, external
restoration or adoption credit. No connection, Raw or analytic completion is
asserted by constructing an atlas candidate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open NormalCone CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryKillingFrame
open NativeActualBoundaryAdjointFrame NativeActualBoundaryOrbifoldAlgebra
open NativeActualBoundaryOrbifoldCharts NativeActualBoundaryLiftCoordinates
open NativeActualBoundaryLiftDomain NativeActualBoundaryLiftHomeomorphism
open NativeActualRelativeAdaptedNormalCharts
open NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualBoundaryAdjointTransitionRegularity


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldAtlas

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Keep the original library transport comparison abstract in C,C'.
This constructor changes no field or quantifier. Its last argument fixes the
physical Fiber E motive before the concrete chart bodies are substituted. -/
private def transitionFromExplicitFiberTransport
    {n : ℕ} {omega0 : ℝ} (C C' : OrbifoldChart E n omega0)
    (change : OpenPartialHomeomorph (Model 4) (Model 4))
    (hsource : change.source ⊆ uniformizingSource G n C.chart)
    (htarget : change.target ⊆ uniformizingSource G n C'.chart)
    (hsmooth : ContDiffOn ℝ ∞ change change.source)
    (hsmoothInv : ContDiffOn ℝ ∞ change.symm change.target)
    (hbase : ∀ q ∈ change.source,
      uniformizingMap G n C'.chart (change q) = uniformizingMap G n C.chart q)
    (linear : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hlinear : ContDiffOn ℝ ∞
      (fun q => (linear q).toContinuousLinearEquiv.toContinuousLinearMap) change.source)
    (hlinearInv : ContDiffOn ℝ ∞
      (fun q => (linear q).symm.toContinuousLinearEquiv.toContinuousLinearMap) change.source)
    (hactual : ∀ (a : OffAxisSource (G := G) n C.chart)
      (b : OffAxisSource (G := G) n C'.chart)
      (ha : a.val ∈ change.source) (hb : b.val = change a.val)
      (he : coverPoint n C'.chart b = coverPoint n C.chart a)
      (T : ASDAdjoint.Fiber E (coverPoint n C.chart a)),
      linear a.val (C.fiberIsometry a T) =
        C'.fiberIsometry b (Eq.ndrec (motive := ASDAdjoint.Fiber E) T he.symm)) :
    OrbifoldTransition E C C' where
  change := change
  source_subset := hsource
  target_subset := htarget
  smooth := hsmooth
  smooth_inverse := hsmoothInv
  base_agreement := hbase
  linear := linear
  linear_smooth := hlinear
  linear_inverse_smooth := hlinearInv
  actual_transition := by
    intro a b ha hb he T
    exact hactual a b ha hb he T

/-- First keep normal-chart and fiber-coordinate data independent of the
large concrete chart record. The equalities below are actual projection
identifications, not new final hypotheses; the concrete call supplies rfl.
All substitution is proved here while C and C' are still abstract. -/
private def transitionFromNamedNormalCharts
    {n : ℕ} {omega0 : ℝ}
    (Ns Nt : AdaptedNormalChart G)
    (Fs : ∀ a : OffAxisSource (G := G) n Ns,
      ASDAdjoint.Fiber E (coverPoint n Ns a) ≃ₗᵢ[ℝ] AdjointModel)
    (Ft : ∀ b : OffAxisSource (G := G) n Nt,
      ASDAdjoint.Fiber E (coverPoint n Nt b) ≃ₗᵢ[ℝ] AdjointModel)
    (C C' : OrbifoldChart E n omega0)
    (hNs : C.chart = Ns) (hNt : C'.chart = Nt)
    (hFs : HEq C.fiberIsometry Fs) (hFt : HEq C'.fiberIsometry Ft)
    (change : OpenPartialHomeomorph (Model 4) (Model 4))
    (hsource : change.source ⊆ uniformizingSource G n Ns)
    (htarget : change.target ⊆ uniformizingSource G n Nt)
    (hsmooth : ContDiffOn ℝ ∞ change change.source)
    (hsmoothInv : ContDiffOn ℝ ∞ change.symm change.target)
    (hbase : ∀ q ∈ change.source,
      uniformizingMap G n Nt (change q) = uniformizingMap G n Ns q)
    (linear : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hlinear : ContDiffOn ℝ ∞
      (fun q => (linear q).toContinuousLinearEquiv.toContinuousLinearMap) change.source)
    (hlinearInv : ContDiffOn ℝ ∞
      (fun q => (linear q).symm.toContinuousLinearEquiv.toContinuousLinearMap) change.source)
    (hactual : ∀ (a : OffAxisSource (G := G) n Ns)
      (b : OffAxisSource (G := G) n Nt)
      (ha : a.val ∈ change.source) (hb : b.val = change a.val)
      (he : coverPoint n Nt b = coverPoint n Ns a)
      (T : ASDAdjoint.Fiber E (coverPoint n Ns a)),
      linear a.val (Fs a T) =
        Ft b (Eq.ndrec (motive := ASDAdjoint.Fiber E) T he.symm)) :
    OrbifoldTransition E C C' := by
  subst Ns
  subst Nt
  have hFsEq : C.fiberIsometry = Fs := eq_of_heq hFs
  have hFtEq : C'.fiberIsometry = Ft := eq_of_heq hFt
  subst Fs
  subst Ft
  exact transitionFromExplicitFiberTransport (G := G) (E := E) C C'
    change hsource htarget hsmooth hsmoothInv hbase linear hlinear hlinearInv hactual

/-- Reduce only the named chart projection, without applying its fibers. -/
private theorem actualBoundaryOrbifoldChart_chart_projection
    (hnu : 0 < nu) (omega : ℝ) (hintegral : (nu : ℝ) * omega = ell)
    (a : Surface d) :
    (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral a).chart =
      actualBoundaryNormalChart G E nu ell B hB a := rfl

/-- HEq permits a separate literal fiber projection proof before any
normal-chart-domain equality is substituted into a physical fiber value. -/
private theorem actualBoundaryOrbifoldChart_fiber_projection
    (hnu : 0 < nu) (omega : ℝ) (hintegral : (nu : ℝ) * omega = ell)
    (a : Surface d) :
    HEq (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral a).fiberIsometry
      (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB a) := HEq.rfl

section Pair

variable (hnu : 0 < nu) (s t : Surface d) (z w : Model 4)
variable (hz : z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s))
variable (hw : w ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB t))
variable (he : uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) z =
  uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB t) w)

theorem actualBoundaryLiftChange_normal (y : Model 4) :
    normalProjection (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he y) =
      normalRotation
        (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates y))
        (normalProjection y) := by
  change normalProjection
    (actualBoundaryLiftHomeomorphism G E nu ell B hB hnu s t z w hz hw he y) = _
  rw [actualBoundaryLiftHomeomorphism_apply, actualNormalJoin_normal]

/-- The sign and exponent are the original inverse killing-gauge character. -/
def actualBoundaryLiftDiagonalCoefficient (y : Model 4) : Circle :=
  (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates y) ^ ell)⁻¹

theorem actualBoundaryLiftDiagonalCoefficient_contDiffAt (y : Model 4)
    (hy : y ∈ (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source) :
    ContDiffAt ℝ ∞ (fun q =>
      (actualBoundaryLiftDiagonalCoefficient G E nu ell B hB hnu s t z w hz hw he q : ℂ)) y := by
  have hd := (actualBoundaryLiftHomeomorphism_source G E nu ell B hB hnu
    s t z w hz hw he y).mp hy.1
  have hp : ContDiffAt ℝ ∞ baseCoordinates y := by
    have hsplit : ContDiffAt ℝ ∞ (fun q : Model 4 => (originalFourCoordinateSplit q).1) y :=
      originalFourCoordinateSplit.contDiff.contDiffAt.fst
    have hfun : baseCoordinates = (fun q : Model 4 => (originalFourCoordinateSplit q).1) := by
      funext q
      exact actualBaseCoordinates_eq_originalSplit q
    rw [hfun]
    exact hsplit
  have hr := (actualBoundaryLiftRoot_contDiffAt_on_domain G E nu ell B hB hnu
    s t z w hz hw he (baseCoordinates y) hd.1).comp y hp
  simpa only [actualBoundaryLiftDiagonalCoefficient, Circle.coe_inv, Circle.coe_pow] using!
    (hr.pow ell).inv (pow_ne_zero ell (Circle.coe_ne_zero _))

/-- The actual physical adjoint transition, retaining the original norm. -/
def actualBoundaryLiftLinear (y : Model 4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualAdjointConjugation (actualDiagonalCircleUnitary
    (actualBoundaryLiftDiagonalCoefficient G E nu ell B hB hnu s t z w hz hw he y))

theorem actualBoundaryLiftLinear_smooth :
    ContDiffOn ℝ ∞ (fun y =>
      (actualBoundaryLiftLinear G E nu ell B hB hnu s t z w hz hw he y).toContinuousLinearEquiv.toContinuousLinearMap)
      (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source :=
  actualAdjointDiagonal_clm_contDiffOn
    (actualBoundaryLiftDiagonalCoefficient G E nu ell B hB hnu s t z w hz hw he) _
    (actualBoundaryLiftDiagonalCoefficient_contDiffAt G E nu ell B hB hnu s t z w hz hw he)

theorem actualBoundaryLiftLinear_inverse_smooth :
    ContDiffOn ℝ ∞ (fun y =>
      (actualBoundaryLiftLinear G E nu ell B hB hnu s t z w hz hw he y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he).source :=
  actualAdjointDiagonal_inverse_clm_contDiffOn
    (actualBoundaryLiftDiagonalCoefficient G E nu ell B hB hnu s t z w hz hw he) _
    (actualBoundaryLiftDiagonalCoefficient_contDiffAt G E nu ell B hB hnu s t z w hz hw he)

/-- Equality on the SAME physical fiber, including the original dependent
transport. The actual lifted normal rotation supplies the frame relation. -/
theorem actualBoundaryLiftLinear_actual_transition
    (a : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (b : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB t))
    (hb : b.val = actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he a.val)
    (hbase : coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) b =
      coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) a)
    (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) a)) :
    actualBoundaryLiftLinear G E nu ell B hB hnu s t z w hz hw he a.val
        (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s a T) =
      actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB t b (Eq.ndrec (motive := ASDAdjoint.Fiber E) T hbase.symm) := by
  have hn : normalProjection b.val = normalRotation
      (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates a.val))
      (normalProjection a.val) := by
    rw [hb, actualBoundaryLiftChange_normal]
  exact (actualBoundaryOffAxisAdjointCoordinates_transition G E nu ell B hB s t
    (actualBoundaryLiftRoot G E nu ell B hB hnu s t z w hz hw he (baseCoordinates a.val))
    a b hn hbase T).symm

/-- Elaborate the complete actual transition function against the ORIGINAL
normal-chart types before any concrete OrbifoldChart projection is expected.
The source-membership argument is retained literally, though the already
proved physical equality itself holds without using that extra restriction. -/
private theorem actualBoundaryLiftLinear_transitionFamily :
    ∀ (a : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
      (b : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB t))
      (_ha : a.val ∈ (actualBoundaryLiftChange G E nu ell B hB hnu
        s t z w hz hw he).source)
      (hb : b.val = actualBoundaryLiftChange G E nu ell B hB hnu
        s t z w hz hw he a.val)
      (hbase : coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) b =
        coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) a)
      (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) a)),
      actualBoundaryLiftLinear G E nu ell B hB hnu s t z w hz hw he a.val
          (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s a T) =
        actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB t b
          (Eq.ndrec (motive := ASDAdjoint.Fiber E) T hbase.symm) := by
  intro a b ha hb hbase T
  exact actualBoundaryLiftLinear_actual_transition G E nu ell B hB hnu
    s t z w hz hw he a b hb hbase T

/-- Every field of the original transition structure is supplied by the same
actual construction. No transition or smooth-extension field is an input. -/
def actualBoundaryOrbifoldTransition (omega : ℝ) (hintegral : (nu : ℝ) * omega = ell) :
    OrbifoldTransition E
      (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral s)
      (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral t) := by
  exact transitionFromNamedNormalCharts (G := G) (E := E) (n := nu) (omega0 := omega)
    (actualBoundaryNormalChart G E nu ell B hB s)
    (actualBoundaryNormalChart G E nu ell B hB t)
    (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s)
    (actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB t)
    (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral s)
    (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral t)
    (actualBoundaryOrbifoldChart_chart_projection G E nu ell B hB hnu omega hintegral s)
    (actualBoundaryOrbifoldChart_chart_projection G E nu ell B hB hnu omega hintegral t)
    (actualBoundaryOrbifoldChart_fiber_projection G E nu ell B hB hnu omega hintegral s)
    (actualBoundaryOrbifoldChart_fiber_projection G E nu ell B hB hnu omega hintegral t)
    (actualBoundaryLiftChange G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftChange_source_subset G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftChange_target_subset G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftChange_smooth G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftChange_smooth_inverse G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftChange_base_agreement G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftLinear G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftLinear_smooth G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftLinear_inverse_smooth G E nu ell B hB hnu s t z w hz hw he)
    (actualBoundaryLiftLinear_transitionFamily G E nu ell B hB hnu
      s t z w hz hw he)

end Pair

/-- The full actual atlas candidate: every surface point and every same-base
pair of uniformizing points is covered, with no off-axis-only restriction. -/
def actualBoundaryOrbifoldAtlas (hnu : 0 < nu) (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) : OrbifoldAtlas E nu omega where
  charts := actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hintegral
  covers_surface := actualBoundaryNormalChart_cover_surface G E nu ell B hB
  overlap s t z w hz hw he :=
    ⟨actualBoundaryOrbifoldTransition G E nu ell B hB hnu s t z w hz hw he omega hintegral,
      actualBoundaryLiftChange_center G E nu ell B hB hnu s t z w hz hw he⟩

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOrbifoldAtlas
end
end

section

/-! The literal original adjoint-model matrix identification. The physical
Frobenius norm remains the normalized half-trace norm. All assertions below
are construction outputs; no model identification or norm hypothesis is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open scoped InnerProductSpace Matrix ComplexConjugate
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis


namespace KnotHolonomy.ContractRevision20261026.NativeActualAdjointModelIdentification

private abbrev b := EuclideanSpace.basisFun (Fin 2) ℂ

/-- Linear matrix coordinates of the same original continuous endomorphism. -/
def actualFrobeniusModelMatrix : FrobeniusEnd SU2Model ≃ₗ[ℂ] Matrix2 :=
  (FrobeniusEnd.operatorLinearEquiv SU2Model).trans
    (LinearMap.toContinuousLinearMap.symm.trans
      (LinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearEquiv)

theorem actualFrobeniusModelMatrix_apply (A : FrobeniusEnd SU2Model) (i j : Fin 2) :
    actualFrobeniusModelMatrix A i j = FrobeniusEnd.toEnd SU2Model A (b j) i := by
  change (LinearMap.toMatrixOrthonormal b) (FrobeniusEnd.toEnd SU2Model A).toLinearMap i j = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  fin_cases i <;> simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

theorem actualFrobeniusModelMatrix_trace (A : FrobeniusEnd SU2Model) :
    Matrix.trace (actualFrobeniusModelMatrix A) =
      LinearMap.trace ℂ SU2Model (FrobeniusEnd.toEnd SU2Model A).toLinearMap := by
  exact (LinearMap.trace_eq_matrix_trace ℂ b.toBasis _).symm

theorem actualFrobeniusModelMatrix_star (A : FrobeniusEnd SU2Model) :
    actualFrobeniusModelMatrix (star A) = (actualFrobeniusModelMatrix A)ᴴ := by
  change (LinearMap.toMatrixOrthonormal b)
    ((FrobeniusEnd.toEnd SU2Model A).adjoint.toLinearMap) = _
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  exact map_star (LinearMap.toMatrixOrthonormal b) _

theorem actualFrobeniusModelMatrix_comp (A B : FrobeniusEnd SU2Model) :
    actualFrobeniusModelMatrix
      ((FrobeniusEnd.toEnd SU2Model A).comp (FrobeniusEnd.toEnd SU2Model B)) =
      actualFrobeniusModelMatrix A * actualFrobeniusModelMatrix B := by
  exact (LinearMap.toMatrixOrthonormal b).map_mul
    (FrobeniusEnd.toEnd SU2Model A).toLinearMap
    (FrobeniusEnd.toEnd SU2Model B).toLinearMap

theorem actualFrobeniusModelMatrix_mem_iff (A : FrobeniusEnd SU2Model) :
    actualFrobeniusModelMatrix A ∈ su2 ↔ A ∈ adjointSubmodule SU2Model := by
  constructor
  · intro h
    constructor
    · change star A = -A
      apply actualFrobeniusModelMatrix.injective
      rw [actualFrobeniusModelMatrix_star, h.1, map_neg]
    · change LinearMap.trace ℂ SU2Model (FrobeniusEnd.toEnd SU2Model A).toLinearMap = 0
      rw [← actualFrobeniusModelMatrix_trace]
      exact h.2
  · intro h
    constructor
    · have hs : star A = -A := h.1
      rw [← actualFrobeniusModelMatrix_star, hs, map_neg]
    · rw [actualFrobeniusModelMatrix_trace]
      exact h.2

/-- The actual traceless skew-Hermitian operator corresponds to its literal matrix. -/
def actualAdjointModelMatrix : AdjointModel ≃ₗ[ℝ] su2 where
  toFun A := ⟨actualFrobeniusModelMatrix A.val,
    (actualFrobeniusModelMatrix_mem_iff A.val).mpr A.property⟩
  invFun A := ⟨actualFrobeniusModelMatrix.symm A.val,
    (actualFrobeniusModelMatrix_mem_iff _).mp (by
      rw [actualFrobeniusModelMatrix.apply_symm_apply]
      exact A.property)⟩
  left_inv A := by
    apply Subtype.ext
    exact actualFrobeniusModelMatrix.symm_apply_apply A.val
  right_inv A := by
    apply Subtype.ext
    exact actualFrobeniusModelMatrix.apply_symm_apply A.val
  map_add' A B := by
    apply Subtype.ext
    exact actualFrobeniusModelMatrix.map_add _ _
  map_smul' r A := by
    apply Subtype.ext
    exact (actualFrobeniusModelMatrix.restrictScalars ℝ).map_smul r A.val

theorem actualAdjointModelMatrix_apply (A : AdjointModel) :
    (actualAdjointModelMatrix A : Matrix2) = modelMatrix A := by
  ext i j
  exact actualFrobeniusModelMatrix_apply A.val i j

def actualAdjointModelCoordinates : AdjointModel ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  actualAdjointModelMatrix.trans SU2HilbertTrace.toActual.symm.toLinearEquiv

theorem actualAdjointModelCoordinates_matrix (A : AdjointModel) :
    SU2HilbertTrace.toMatrix (actualAdjointModelCoordinates A) = modelMatrix A := by
  change SU2HilbertTrace.toMatrix (SU2HilbertTrace.toActual.symm
    (actualAdjointModelMatrix A)) = _
  rw [SU2HilbertTrace.toMatrix_symm, actualAdjointModelMatrix_apply]

/-- Exact half-trace normalization on the unchanged physical adjoint model. -/
theorem actualAdjointModelCoordinates_inner (A B : AdjointModel) :
    inner ℝ (actualAdjointModelCoordinates A) (actualAdjointModelCoordinates B) =
      inner ℝ A B := by
  rw [SU2HilbertTrace.inner_eq_neg_half_trace,
    actualAdjointModelCoordinates_matrix, actualAdjointModelCoordinates_matrix]
  have hA : (actualFrobeniusModelMatrix A.val)ᴴ = -actualFrobeniusModelMatrix A.val :=
    ((actualFrobeniusModelMatrix_mem_iff A.val).mpr A.property).1
  have htrace : LinearMap.trace ℂ SU2Model
      (((FrobeniusEnd.toEnd SU2Model A.val).adjoint.comp
        (FrobeniusEnd.toEnd SU2Model B.val)).toLinearMap) =
      Matrix.trace ((actualFrobeniusModelMatrix A.val)ᴴ *
        actualFrobeniusModelMatrix B.val) := by
    have hm := actualFrobeniusModelMatrix_comp (star A.val) B.val
    rw [actualFrobeniusModelMatrix_star] at hm
    exact (actualFrobeniusModelMatrix_trace
      ((FrobeniusEnd.toEnd SU2Model (star A.val)).comp
        (FrobeniusEnd.toEnd SU2Model B.val))).symm.trans
      (congrArg Matrix.trace hm)
  change -(1 / 2 : ℝ) * (Matrix.trace (modelMatrix A * modelMatrix B)).re =
    (inner ℂ A.val B.val).re
  rw [FrobeniusEnd.inner_eq_trace, htrace, hA, Matrix.neg_mul, Matrix.trace_neg]
  have hma : actualFrobeniusModelMatrix A.val = modelMatrix A :=
    actualAdjointModelMatrix_apply A
  have hmb : actualFrobeniusModelMatrix B.val = modelMatrix B :=
    actualAdjointModelMatrix_apply B
  rw [hma, hmb]
  simp [Complex.mul_re]

/-- A literal inhabitant of the original output subtype, including every entry. -/
def actualAdjointModelIdentification : ModelIdentification :=
  ⟨actualAdjointModelCoordinates.isometryOfInner actualAdjointModelCoordinates_inner,
    actualAdjointModelCoordinates_matrix⟩

theorem actualAdjointModelIdentificationGoal : ModelIdentificationGoal :=
  ⟨actualAdjointModelIdentification⟩

end KnotHolonomy.ContractRevision20261026.NativeActualAdjointModelIdentification
end
end

section

/-!
The literal original AtlasReductionCondition for the SAME actually constructed
B-dependent metric data, normal reduction and full orbifold atlas. This uses
the existing actual physical-frame projection calculation. No atlas, frame,
projection equality or chart compatibility is supplied as a new hypothesis.
Full cover-connection regularity and native adjoint derivatives are separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualBoundaryKillingFrame NativeActualBoundaryOrbifoldAtlas

run_cmd do
  let env ← Lean.getEnv
  if env.contains `KnotHolonomy.ContractRevision20261027.NativeActualBoundaryAtlasReduction.actualBoundaryAtlasReductionCondition then
    throwError "Actual boundary atlas reduction already has an owner"

namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryAtlasReduction
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Every original chart is the same metric chart, and its first complex
coordinate is exactly the same R_B line on every original off-axis point. -/
theorem actualBoundaryAtlasReductionCondition (hnu : 0 < nu) (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) :
    ASDReference.AtlasReductionCondition E
      (actualBoundaryMetricData G E nu ell B hB hnu)
      (actualBoundaryNormalReduction G E nu ell B hB)
      (actualBoundaryOrbifoldAtlas G E nu ell B hB hnu omega hintegral) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  constructor
  · intro s
    rfl
  · intro s z hq v
    exact actualBoundaryOffAxisKillingCoordinates_projection G E nu ell B hB s z v

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryAtlasReduction
end
end

