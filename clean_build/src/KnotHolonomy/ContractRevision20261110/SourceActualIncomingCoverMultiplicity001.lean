import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001

/-!
The literal fixed-ball incoming cover has exactly n sheets off its fixed
planar divisor. The actual plane/normal splitting identifies its fibres
with the already verified radius-preserving normal cover fibres. The ball
restriction loses no sheet, by the same norm identity. No outgoing cap,
new metric, or assumed covering multiplicity is substituted.

DRAFT_UNCOMPILED: the native verification and exact-owner audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverMultiplicity001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverDeck
open SourceNativeComplexCover SourceActualIncomingBallNative001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapComplement
open SourceActualIncomingNativeCapGauge001

def incomingNativeCoverNormalFiberEquiv (n : ℕ) (v : E4) :
    {w : E4 // incomingNativeCover n w = incomingNativeCover n v} ≃
      {z : ℂ // nativeComplexCover n z = nativeComplexCover n (incomingNormalCoordinate v)} where
  toFun w := ⟨incomingNormalCoordinate w.val, by
    simpa only [incomingNativeCover_normal] using congrArg incomingNormalCoordinate w.property⟩
  invFun z := ⟨incomingPlaneProjection v + incomingNormalEmbedding z.val, by
    rw [incomingNativeCover, map_add, incomingPlaneProjection_idempotent,
      incomingPlaneProjection_embedding, add_zero, map_add,
      incomingNormalCoordinate_plane, incomingNormalCoordinate_embedding, zero_add, z.property]
    rfl⟩
  left_inv w := by
    apply Subtype.ext
    have hp : incomingPlaneProjection w.val = incomingPlaneProjection v := by
      simpa only [incomingNativeCover_plane] using congrArg incomingPlaneProjection w.property
    change incomingPlaneProjection v + incomingNormalEmbedding (incomingNormalCoordinate w.val) = w.val
    rw [←hp]
    exact incomingPlane_normal_split w.val
  right_inv z := by
    apply Subtype.ext
    exact by simp only [map_add, incomingNormalCoordinate_plane,
      incomingNormalCoordinate_embedding, zero_add]

def incomingNativeComplexNormalFiberEquiv (n : ℕ) (z : ℂ) :
    {w : ℂ // nativeComplexCover n w = nativeComplexCover n z} ≃
      {v : E2 // coverMap n v = coverMap n (Complex.orthonormalBasisOneI.repr z)} where
  toFun w := ⟨Complex.orthonormalBasisOneI.repr w.val, by
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    exact w.property⟩
  invFun v := ⟨Complex.orthonormalBasisOneI.repr.symm v.val, by
    rw [nativeComplexCover, Complex.orthonormalBasisOneI.repr.apply_symm_apply]
    exact congrArg normalComplexCLM v.property⟩
  left_inv w := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply w.val)
  right_inv v := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply v.val)

theorem incomingNativeCoverNormalCoordinate_repr_ne_zero {v : E4}
    (hv : incomingNormalCoordinate v ≠ 0) :
    Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate v) ≠ 0 := by
  intro h
  apply hv
  apply Complex.orthonormalBasisOneI.repr.injective
  simpa only [map_zero] using h

def incomingNativeCoverFiberFinEquiv (n : ℕ) (hn : 0 < n) (v : E4)
    (hv : incomingNormalCoordinate v ≠ 0) :
    {w : E4 // incomingNativeCover n w = incomingNativeCover n v} ≃ Fin n :=
  ((incomingNativeCoverNormalFiberEquiv n v).trans
    (incomingNativeComplexNormalFiberEquiv n (incomingNormalCoordinate v))).trans
      (actualAngleCoverFiberEquiv n hn
        (Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate v))
        (incomingNativeCoverNormalCoordinate_repr_ne_zero hv)).symm

theorem incomingNativeCover_fiber_card (n : ℕ) (hn : 0 < n) (v : E4)
    (hv : incomingNormalCoordinate v ≠ 0) :
    Nat.card {w : E4 // incomingNativeCover n w = incomingNativeCover n v} = n := by
  rw [Nat.card_congr (incomingNativeCoverFiberFinEquiv n hn v hv), Nat.card_fin]

theorem incomingNativeCover_finite_fiber (n : ℕ) (hn : 0 < n) (y : E4)
    (hy : incomingNormalCoordinate y ≠ 0) :
    (incomingNativeCover n ⁻¹' {y}).Finite := by
  obtain ⟨v, rfl⟩ := incomingNativeCover_surjective n hn y
  have hv : incomingNormalCoordinate v ≠ 0 := by
    intro h
    exact hy ((incomingNativeCover_axis_iff n v).mpr h)
  let e := incomingNativeCoverFiberFinEquiv n hn v hv
  letI : Finite (incomingNativeCover n ⁻¹' {incomingNativeCover n v}) := by
    change Finite {w : E4 // incomingNativeCover n w = incomingNativeCover n v}
    exact Finite.of_injective e e.injective
  exact Set.toFinite _

/-- Every whole-space preimage lies in the SAME punctured unit ball. -/
def incomingNativeCapWholeFiberEquiv (n : ℕ) (p : incomingComplementOpen) :
    {q : incomingComplementOpen // actualIncomingNativeCapProjection n q =
      actualIncomingNativeCapProjection n p} ≃
    {v : E4 // incomingNativeCover n v = incomingNativeCover n p.val.val} where
  toFun q := ⟨q.val.val.val, congrArg (fun a : incomingComplementOpen => a.val.val) q.property⟩
  invFun v :=
    let hm : v.val ∈ incomingCapBall := by
      change dist v.val 0 < 1
      rw [dist_zero_right, ←incomingNativeCover_norm n v.val, v.property,
        incomingNativeCover_norm]
      simpa only [dist_zero_right] using
        (show dist p.val.val 0 < 1 from p.val.property)
    let hn : incomingNormalCoordinate v.val ≠ 0 := by
      intro hz
      apply actualIncomingCapNormal_ne_zero p
      apply (incomingNativeCover_axis_iff n p.val.val).mp
      rw [←v.property]
      exact (incomingNativeCover_axis_iff n v.val).mpr hz
    ⟨⟨⟨v.val, hm⟩, fun h => hn ((incomingNormalCoordinate_zero_iff v.val).mpr h)⟩,
      Subtype.ext (Subtype.ext v.property)⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv v := by apply Subtype.ext; rfl

def incomingNativeCapFiberFinEquiv (n : ℕ) (hn : 0 < n) (p : incomingComplementOpen) :
    {q : incomingComplementOpen // actualIncomingNativeCapProjection n q =
      actualIncomingNativeCapProjection n p} ≃ Fin n :=
  (incomingNativeCapWholeFiberEquiv n p).trans
    (incomingNativeCoverFiberFinEquiv n hn p.val.val (actualIncomingCapNormal_ne_zero p))

theorem actualIncomingNativeCapProjection_fiber_card (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    Nat.card {p : incomingComplementOpen // actualIncomingNativeCapProjection n p = q} = n := by
  obtain ⟨p, rfl⟩ := actualIncomingNativeCapProjection_surjective n hn q
  rw [Nat.card_congr (incomingNativeCapFiberFinEquiv n hn p), Nat.card_fin]

theorem actualIncomingNativeCapProjection_finite_fiber (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    (actualIncomingNativeCapProjection n ⁻¹' {q}).Finite := by
  obtain ⟨p, rfl⟩ := actualIncomingNativeCapProjection_surjective n hn q
  let e := incomingNativeCapFiberFinEquiv n hn p
  letI : Finite (actualIncomingNativeCapProjection n ⁻¹' {actualIncomingNativeCapProjection n p}) := by
    change Finite {u : incomingComplementOpen // actualIncomingNativeCapProjection n u =
      actualIncomingNativeCapProjection n p}
    exact Finite.of_injective e e.injective
  exact Set.toFinite _

#print axioms incomingNativeCoverFiberFinEquiv
#print axioms incomingNativeCover_finite_fiber
#print axioms incomingNativeCapWholeFiberEquiv
#print axioms actualIncomingNativeCapProjection_fiber_card
#print axioms actualIncomingNativeCapProjection_finite_fiber
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverMultiplicity001
