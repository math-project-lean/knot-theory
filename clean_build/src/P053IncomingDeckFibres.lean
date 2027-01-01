import P053AuxiliaryQuotientTopology
import P037OriginalBoundaryActions

/-! Full incoming-cap and cylinder physical fibres are the original finite
deck orbits. The cap argument uses its actual radial homeomorphism and
the original boundary orbit theorem, including the central branch point. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient
open Geometry Geometry.GG41Original
open P037IncomingGeometry P037IncomingAuxiliary P037OriginalFlat P037ActualNative
open GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open SourceActualIncomingMetricDeck001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

theorem finiteDeck_natCast {M : Type*} [TopologicalSpace M] {n : ℕ} [NeZero n]
    (f : M ≃ₜ M) (period : ∀ p, f^[n] p = p) (j : ℕ) (p : M) :
    nativeFiniteDeck f (j : ZMod n) p = f^[j] p := by
  rw [nativeFiniteDeck, nativeIterateHomeomorph_apply, ZMod.val_natCast]
  exact (show Function.IsPeriodicPt (f : M → M) n p from period p).iterate_mod_apply j

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]

def radialPoint (r : ℝ) (p : UnitS3) : ActualIncomingNativeCap x d :=
  (radialHomeomorph x d).symm (r • p.val)

theorem radialPoint_radial (r : ℝ) (p : UnitS3) :
    radialHomeomorph x d (radialPoint x d r p) = r • p.val :=
  (radialHomeomorph x d).apply_symm_apply _

theorem radialPoint_positive (r : ℝ) (p : UnitS3) :
    positiveDeck x d n (radialPoint x d r p) =
      radialPoint x d r (incomingPositive n p) := by
  apply (radialHomeomorph x d).injective
  rw [positiveDeck, nativeRotation_radial, radialPoint_radial, radialPoint_radial]
  change incomingMetricRotationIsometry (deckCircle n 1) (r • p.val) =
    r • incomingMetricRotationIsometry (deckCircle n 1) p.val
  exact map_smul _ _ _

theorem incomingCap_fibre (p q : ActualIncomingNativeCap x d)
    (h : physicalProjection x d n p = physicalProjection x d n q) :
    ∃ k : ZMod n, finiteDeck x d k p = q := by
  have hnorm : ‖radialHomeomorph x d p‖ = ‖radialHomeomorph x d q‖ := by
    have he := congrArg (fun z => ‖radialHomeomorph x d z‖) h
    simpa only [physicalProjection_radial, incomingNativeCover_norm] using he
  by_cases hp : radialHomeomorph x d p = 0
  · have hq : radialHomeomorph x d q = 0 := by
      apply norm_eq_zero.mp
      rw [← hnorm, hp, norm_zero]
    exact ⟨0, (finiteDeck_zero x d p).trans
      ((radialHomeomorph x d).injective (hp.trans hq.symm))⟩
  · have hq : radialHomeomorph x d q ≠ 0 := by
      intro hz
      apply hp
      apply norm_eq_zero.mp
      rw [hnorm,hz,norm_zero]
    let r := ‖radialHomeomorph x d p‖
    let u := unitDirection (radialHomeomorph x d p) hp
    let v := unitDirection (radialHomeomorph x d q) hq
    have hr : r ≠ 0 := norm_ne_zero_iff.mpr hp
    have hpR : r • u.val = radialHomeomorph x d p := radius_unitDirection _ hp
    have hqR : r • v.val = radialHomeomorph x d q := by
      dsimp [r]
      rw [hnorm]
      exact radius_unitDirection _ hq
    have he : incomingNativeCover n (radialHomeomorph x d p) =
        incomingNativeCover n (radialHomeomorph x d q) := by
      simpa only [physicalProjection_radial] using congrArg (radialHomeomorph x d) h
    have huv : incomingNativeSphereMap n u = incomingNativeSphereMap n v := by
      have hs : r • incomingNativeCover n u.val = r • incomingNativeCover n v.val := by
        rw [← incomingNativeCover_nonneg_smul n r (norm_nonneg _) u.val,
          ← incomingNativeCover_nonneg_smul n r (norm_nonneg _) v.val, hpR, hqR]
        exact he
      apply Subtype.ext
      change incomingNativeCover n u.val = incomingNativeCover n v.val
      have hc := congrArg (fun z : E4 => r⁻¹ • z) hs
      simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using hc
    obtain ⟨j,hj⟩ := GG39bBoundaryDescent.incomingProjection_fibre n (NeZero.pos n) v u huv.symm
    have ep : radialPoint x d r u = p :=
      (radialHomeomorph x d).injective ((radialPoint_radial x d r u).trans hpR)
    have eq : radialPoint x d r v = q :=
      (radialHomeomorph x d).injective ((radialPoint_radial x d r v).trans hqR)
    have hi : (positiveDeck x d n)^[j] p = q := by
      rw [← ep, ← eq]
      exact ((show Semiconj (radialPoint x d r) (incomingPositive n) (positiveDeck x d n)
        from fun y => (radialPoint_positive x d n r y).symm).iterate_right j u).symm.trans
          (congrArg (radialPoint x d r) hj)
    refine ⟨(j : ZMod n), ?_⟩
    change nativeFiniteDeck (positiveDeck x d n) (j : ZMod n) p = q
    exact (finiteDeck_natCast (positiveDeck x d n)
      (positiveDeck_period x d n (NeZero.pos n)) j p).trans hi

theorem incomingCylinder_fibre (p q : IncomingCylinder)
    (h : Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ) p =
      Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ) q) :
    ∃ k : ZMod n, incomingCylinderFiniteDiffeomorph n k p = q := by
  have hbase := congrArg Prod.fst h
  have htime0 := congrArg (fun z : UnitS3 × ℝ => z.2) h
  have htime : p.2 = q.2 := htime0
  obtain ⟨j,hj⟩ := GG39bBoundaryDescent.incomingProjection_fibre n (NeZero.pos n)
    q.1 p.1 hbase.symm
  refine ⟨(j : ZMod n), ?_⟩
  change nativeFiniteDeck (incomingCylinderPositive n) (j : ZMod n) p = q
  rw [finiteDeck_natCast _ (incomingCylinderPositive_period n (NeZero.pos n))]
  apply Prod.ext
  · exact ((show Semiconj (Prod.fst : IncomingCylinder → IncomingBoundary)
      (incomingCylinderPositive n) (incomingPositive n) from fun _ => rfl).iterate_right j p).trans hj
  · have ht := (show Semiconj (Prod.snd : IncomingCylinder → ℝ)
      (incomingCylinderPositive n) id from fun _ => rfl).iterate_right j p
    have ht' : ((incomingCylinderPositive n)^[j] p).2 = p.2 := by simpa using ht
    exact ht'.trans htime

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.incomingCap_fibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.incomingCylinder_fibre
