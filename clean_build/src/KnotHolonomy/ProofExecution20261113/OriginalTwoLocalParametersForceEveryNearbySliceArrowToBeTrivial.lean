import KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice

noncomputable section
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

open KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoLocalParametersForceEveryNearbySliceArrowToBeTrivial

universe u

section

variable {P X V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ P] in
private theorem uniquenessRectangle
    (G : P → X → X) (x : X) (R : X →L[ℝ] V) (c : X → P)
    (hu : ∀ᶠ q : P × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) :
    ∃ A ∈ 𝓝 (0 : P), ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ p ∈ A, ∀ z ∈ W, G p z - x ∈ R.ker → p = c z := by
  let S := {q : P × X | G q.1 q.2 - x ∈ R.ker → q.1 = c q.2}
  have hS : S ∈ 𝓝 (0, x) := hu
  obtain ⟨A, hA, D, hD, hsub⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨W, hWD, hW, hxW⟩ := mem_nhds_iff.mp hD
  refine ⟨A, hA, W, hW, hxW, ?_⟩
  intro p hp z hz
  have hs : (p, z) ∈ S := hsub ⟨hp, hWD hz⟩
  exact hs

private theorem closedPiece
    (G : P → X → X) (x : X) (R : X →L[ℝ] V) (c : X → P)
    (hc : c x = 0) (hd : ContDiffAt ℝ ∞ c x)
    (hg : Continuous (fun q : P × X => G q.1 q.2))
    (A : Set P) (hA : A ∈ 𝓝 (0 : P)) (W : Set X) (hW : W ∈ 𝓝 x)
    (hu : ∀ p ∈ A, ∀ z ∈ W, G p z - x ∈ R.ker → p = c z)
    (J : P → X) (hJ : ContinuousAt J 0) (hJ0 : J 0 = x)
    (hback : ∀ p, G (-p) (J p) = x) :
    ∃ C : Set X, IsClosed C ∧ (∀ᶠ p in 𝓝 0, J p ∈ C) ∧
      ∀ z ∈ C, z ∈ W ∧ c z ∈ A ∧ G (c z) z = x := by
  obtain ⟨D, hD, hdc⟩ := contDiffAt_zero.mp (hd.of_le zero_le)
  have ht : Tendsto c (𝓝 x) (𝓝 0) := by
    simpa only [hc] using hd.continuousAt.tendsto
  have hsmall : (D ∩ W) ∩ c ⁻¹' A ∈ 𝓝 x :=
    inter_mem (inter_mem hD hW) (ht hA)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hsmall
  let B := Metric.closedBall x r
  have hBD : B ⊆ D := fun _ hz => (hsub hz).1.1
  have hBW : B ⊆ W := fun _ hz => (hsub hz).1.2
  have hcB : ContinuousOn c B := hdc.mono hBD
  have hpair : ContinuousOn (fun z => (c z, z)) B := hcB.prodMk continuousOn_id
  have hact : ContinuousOn (fun z => G (c z) z) B :=
    hg.comp_continuousOn' hpair
  let C := {z ∈ B | G (c z) z = x}
  have hclosed : IsClosed B := Metric.isClosed_closedBall
  have hconst : ContinuousOn (fun _ : X => x) B := continuousOn_const
  refine ⟨C, hclosed.isClosed_eq hact hconst, ?_, ?_⟩
  · have hjt : Tendsto J (𝓝 0) (𝓝 x) := by
      simpa only [hJ0] using hJ.tendsto
    have hneg : Tendsto (fun p : P => -p) (𝓝 0) (𝓝 0) := by
      have ht0 : Tendsto (fun p : P => p) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [neg_zero] using ht0.neg
    have hJB : ∀ᶠ p in 𝓝 0, J p ∈ B := hjt (Metric.closedBall_mem_nhds x hr)
    have hnegA : ∀ᶠ p in 𝓝 (0 : P), -p ∈ A := hneg hA
    filter_upwards [hJB, hnegA] with p hp ha
    have hker : G (-p) (J p) - x ∈ R.ker := by
      rw [hback p, sub_self]
      exact R.ker.zero_mem
    have heq := hu (-p) ha (J p) (hBW hp) hker
    refine ⟨hp, ?_⟩
    rw [← heq, hback]
  · intro z hz
    exact ⟨hBW hz.1, (hsub hz.1).2, hz.2⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem compareParameters
    (G : P → X → X) (x : X) (R : X →L[ℝ] V) (c : X → P)
    (A : Set P) (W : Set X)
    (hu : ∀ p ∈ A, ∀ z ∈ W, G p z - x ∈ R.ker → p = c z)
    (Ad : (X → X) → Prop)
    (hcomp : ∀ F H, Ad F → Ad H → Ad (F ∘ H))
    (hG : ∀ p, Ad (G p))
    (hfree : ∀ F, Ad F → F x = x → ∀ z, F z = z)
    (H F : X → X) (hH : Ad H) (hF : Ad F)
    (p q : P) (hp : p ∈ A) (hq : q ∈ A)
    (hpx : G p (H x) = x) (hqx : G q (H (F x)) = x)
    (a b : X) (hab : F a = b) (ha : a - x ∈ R.ker) (hb : b - x ∈ R.ker)
    (hz : H b ∈ W) : ∀ z, F z = z := by
  have hleft : ∀ z, G p (H z) = z :=
    hfree (G p ∘ H) (hcomp _ _ (hG p) hH) hpx
  have hright : ∀ z, G q (H (F z)) = z :=
    hfree (G q ∘ (H ∘ F)) (hcomp _ _ (hG q) (hcomp _ _ hH hF)) hqx
  have hqa : G q (H b) = a := by
    rw [← hab]
    exact hright a
  have hpc : p = c (H b) := hu p hp (H b) hz (by rw [hleft b]; exact hb)
  have hqc : q = c (H b) := hu q hq (H b) hz (by rw [hqa]; exact ha)
  have hpq : p = q := hpc.trans hqc.symm
  intro z
  calc
    F z = G p (H (F z)) := (hleft (F z)).symm
    _ = G q (H (F z)) := by rw [hpq]
    _ = z := hright z

end

theorem two_local_parameters_force_every_nearby_slice_arrow_to_be_trivial :
    ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ Ad : (X → X) → Prop,
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ p, Ad (G p)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    ∀ J : P → X, ContinuousAt J 0 → J 0 = x → (∀ p, G (-p) (J p) = x) →
    ∃ C : Set X, IsClosed C ∧ (∀ᶠ p in 𝓝 0, J p ∈ C) ∧
      (∀ z ∈ C, ∃ p, G p z = x) ∧
      ∀ H : X → X, Ad H → ContinuousAt H x → H x ∈ C →
      ∀ (F : ℕ → X → X) (a b : ℕ → X),
        (∀ n, Ad (F n)) → Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
        (∀ n, F n (a n) = b n) →
        (∀ n, a n - x ∈ R.ker) → (∀ n, b n - x ∈ R.ker) →
        (∀ᶠ n in atTop, H (F n x) ∈ C) → ∀ᶠ n in atTop, ∀ z, F n z = z := by
  intro P X V _ _ _ _ _ _ _ _ _ G x U R e hG0 hsmooth hder he Ad hcomp hG hfree J hJ hJ0 hback
  obtain ⟨c, hc, hd, _, hu, _⟩ :=
    a_single_invertible_orbit_test_gives_the_unique_smooth_local_slice
      P X V G x U R e hG0 hsmooth hder he
  obtain ⟨A, hA, W, hW, hxW, hrect⟩ := uniquenessRectangle G x R c hu
  obtain ⟨C, hclosed, hJC, hC⟩ :=
    closedPiece G x R c hc hd hsmooth.continuous A hA W (hW.mem_nhds hxW)
      hrect J hJ hJ0 hback
  refine ⟨C, hclosed, hJC, fun z hz => ⟨c z, (hC z hz).2.2⟩, ?_⟩
  intro H hH hcont hHx F a b hF _ hb hab haK hbK hevent
  obtain ⟨hbase, hp, hpx⟩ := hC (H x) hHx
  have hnear : ∀ᶠ n in atTop, H (b n) ∈ W :=
    (hcont.tendsto.comp hb) (hW.mem_nhds hbase)
  filter_upwards [hevent, hnear] with n hn hz
  obtain ⟨_, hq, hqx⟩ := hC (H (F n x)) hn
  exact compareParameters G x R c A W hrect Ad hcomp hG hfree H (F n) hH (hF n)
    (c (H x)) (c (H (F n x))) hp hq hpx hqx (a n) (b n) (hab n) (haK n) (hbK n) hz

private theorem checkedExpected :
  ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ Ad : (X → X) → Prop,
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ p, Ad (G p)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    ∀ J : P → X, ContinuousAt J 0 → J 0 = x → (∀ p, G (-p) (J p) = x) →
    ∃ C : Set X, IsClosed C ∧ (∀ᶠ p in 𝓝 0, J p ∈ C) ∧
      (∀ z ∈ C, ∃ p, G p z = x) ∧
      ∀ H : X → X, Ad H → ContinuousAt H x → H x ∈ C →
      ∀ (F : ℕ → X → X) (a b : ℕ → X),
        (∀ n, Ad (F n)) → Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
        (∀ n, F n (a n) = b n) →
        (∀ n, a n - x ∈ R.ker) → (∀ n, b n - x ∈ R.ker) →
        (∀ᶠ n in atTop, H (F n x) ∈ C) → ∀ᶠ n in atTop, ∀ z, F n z = z := two_local_parameters_force_every_nearby_slice_arrow_to_be_trivial.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoLocalParametersForceEveryNearbySliceArrowToBeTrivial
