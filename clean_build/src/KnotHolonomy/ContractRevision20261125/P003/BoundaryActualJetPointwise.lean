import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetReadback

/-! Pointwise original-jet readback on the original boundary carrier.
It discharges the inverse-chart base-point equality before tangent values
are supplied, and proves linearity of every original coefficient directly
on the same actual I01 core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetPointwise
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCore BoundaryActualCoreRecovery
open BoundaryActualJetFamilies BoundaryActualPrimitiveReadback BoundaryOriginalJetRanks
open BoundaryActualJetReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem scalarJetAt_regular_point (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side)
    (p q : Complement (ASDGeometry.endKnot (K := K) side))
    (hq : q ∈ (regularChart _ p).source) (k : ℕ)
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) q) :
    scalarJetAt S hS side u k q v = scalarJet S hS side u k (.inr p) (regularChart _ p q)
      (fun j => chartForward _ p (⟨q,v (Fin.cast (tensorRank_eq_add 0 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))) := by
  have h := regular_scalarJet_readback S hS side u p k (regularChart _ p q)
    ((regularChart _ p).map_source hq)
  unfold regularRho at h
  rw [(regularChart _ p).left_inv hq] at h
  exact h v

theorem covectorJetAt_regular_point (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side)
    (p q : Complement (ASDGeometry.endKnot (K := K) side))
    (hq : q ∈ (regularChart _ p).source) (k : ℕ)
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) q) :
    covectorJetAt S hS side u k q v = covectorJet S hS side u k (.inr p) (regularChart _ p q)
      (fun j => chartForward _ p (⟨q,v (Fin.cast (tensorRank_eq_add 1 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))) := by
  have h := regular_covectorJet_readback S hS side u p k (regularChart _ p q)
    ((regularChart _ p).map_source hq)
  unfold regularRho at h
  rw [(regularChart _ p).left_inv hq] at h
  exact h v

def scalarJetAtLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (k : ℕ) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) q) : Core S hS side →ₗ[ℝ] HilbertSU2 where
  toFun u := scalarJetAt S hS side u k q v
  map_add' u w := by
    simp only [scalarJetAt_regular_point S hS side _ q q (mem_chart_source E3 q)]
    exact congrArg (fun T : NativeOrdered 3 (0+k) HilbertSU2 => T
      (fun j => chartForward _ q (⟨q,v (Fin.cast (tensorRank_eq_add 0 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))))
      ((scalarJetLinear S hS side k (.inr q) (regularChart _ q q)
        ((regularChart _ q).map_source (mem_chart_source E3 q))).map_add u w)
  map_smul' r u := by
    simp only [scalarJetAt_regular_point S hS side _ q q (mem_chart_source E3 q)]
    exact congrArg (fun T : NativeOrdered 3 (0+k) HilbertSU2 => T
      (fun j => chartForward _ q (⟨q,v (Fin.cast (tensorRank_eq_add 0 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))))
      ((scalarJetLinear S hS side k (.inr q) (regularChart _ q q)
        ((regularChart _ q).map_source (mem_chart_source E3 q))).map_smul r u)

def covectorJetAtLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (k : ℕ) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) q) : Core S hS side →ₗ[ℝ] HilbertSU2 where
  toFun u := covectorJetAt S hS side u k q v
  map_add' u w := by
    simp only [covectorJetAt_regular_point S hS side _ q q (mem_chart_source E3 q)]
    exact congrArg (fun T : NativeOrdered 3 (1+k) HilbertSU2 => T
      (fun j => chartForward _ q (⟨q,v (Fin.cast (tensorRank_eq_add 1 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))))
      ((covectorJetLinear S hS side k (.inr q) (regularChart _ q q)
        ((regularChart _ q).map_source (mem_chart_source E3 q))).map_add u w)
  map_smul' r u := by
    simp only [covectorJetAt_regular_point S hS side _ q q (mem_chart_source E3 q)]
    exact congrArg (fun T : NativeOrdered 3 (1+k) HilbertSU2 => T
      (fun j => chartForward _ q (⟨q,v (Fin.cast (tensorRank_eq_add 1 k).symm j)⟩ :
        TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)))))
      ((covectorJetLinear S hS side k (.inr q) (regularChart _ q q)
        ((regularChart _ q).map_source (mem_chart_source E3 q))).map_smul r u)

@[simp] theorem scalarJetAtLinear_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) q) (u : Core S hS side) :
    scalarJetAtLinear S hS side k q v u = scalarJetAt S hS side u k q v := rfl

@[simp] theorem covectorJetAtLinear_apply (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) q) (u : Core S hS side) :
    covectorJetAtLinear S hS side k q v u = covectorJetAt S hS side u k q v := rfl

#print axioms scalarJetAt_regular_point
#print axioms covectorJetAt_regular_point
#print axioms scalarJetAtLinear
#print axioms covectorJetAtLinear

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetPointwise
