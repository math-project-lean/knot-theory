import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice

universe u

section

variable {P X V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem actionDifferential (G : P → X → X) (x : X) (U : P →L[ℝ] X)
    (hzero : ∀ z, G 0 z = z)
    (horbit : ∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0)
    (D : P × X →L[ℝ] X)
    (hd : HasFDerivAt (fun q : P × X => G q.1 q.2) D (0, x)) :
    ∀ p z, D (p, z) = U p + z := by
  have hp (p : P) : D (p, 0) = U p := by
    have hline : HasDerivAt (fun t : ℝ => t • p) p 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const p
    have hcurve := hline.prodMk (hasDerivAt_const (0 : ℝ) x)
    have hc : HasDerivAt (fun t : ℝ => G (t • p) x) (D (p, 0)) 0 :=
      hd.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
    exact hc.unique (horbit p)
  have hz (z : X) : D (0, z) = z := by
    let i : X →L[ℝ] P × X :=
      (0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X)
    have hi : HasFDerivAt (fun y : X => G 0 y) (D.comp i) x :=
      hd.comp (f := i) x i.hasFDerivAt
    have hi' : HasFDerivAt (fun y : X => G 0 y) (ContinuousLinearMap.id ℝ X) x := by
      simp only [hzero]
      exact hasFDerivAt_id x
    exact DFunLike.congr_fun (hi.unique hi') z
  intro p z
  have hsplit : (p, z) = (p, (0 : X)) + ((0 : P), z) := by
    exact Prod.ext (add_zero p).symm (zero_add z).symm
  rw [hsplit, map_add, hp, hz]

private theorem triangularDifferential (G : P → X → X) (x : X)
    (R : X →L[ℝ] V) (e : P ≃L[ℝ] V)
    (D : P × X →L[ℝ] X)
    (hd : HasFDerivAt (fun q : P × X => G q.1 q.2) D (0, x))
    (hrow : ∀ p z, R (D (p, z)) = e p + R z) :
    ∃ T : (P × X) ≃L[ℝ] (V × X),
      HasFDerivAt (fun q : P × X => (R (G q.1 q.2 - x), q.2))
        T.toContinuousLinearMap (0, x) := by
  let A := (R.comp D).prod (ContinuousLinearMap.snd ℝ P X)
  let fst := ContinuousLinearMap.fst ℝ V X
  let snd := ContinuousLinearMap.snd ℝ V X
  let S := (e.symm.toContinuousLinearMap.comp (fst - R.comp snd)).prod snd
  have hA (q : P × X) : A q = (e q.1 + R q.2, q.2) :=
    Prod.ext (hrow q.1 q.2) rfl
  have hS (q : V × X) : S q = (e.symm (q.1 - R q.2), q.2) := rfl
  have hleft : Function.LeftInverse S A := by
    intro q
    rw [hS, hA]
    simp
  have hright : Function.RightInverse S A := by
    intro q
    rw [hA, hS]
    simp
  refine ⟨ContinuousLinearEquiv.equivOfInverse A S hleft hright, ?_⟩
  have hr : HasFDerivAt (fun q : P × X => R (G q.1 q.2 - x)) (R.comp D) (0, x) :=
    R.hasFDerivAt.comp (0, x) (hd.sub_const x)
  exact hr.prodMk (ContinuousLinearMap.snd ℝ P X).hasFDerivAt

private theorem sliceFromChart (G : P → X → X) (x : X) (R : X →L[ℝ] V)
    (hzero : ∀ z, G 0 z = z)
    (E : OpenPartialHomeomorph (P × X) (V × X))
    (hgraph : ∀ q, E q = (R (G q.1 q.2 - x), q.2))
    (hsrc : (0, x) ∈ E.source)
    (hinv : ContDiffAt ℝ ∞ E.symm (0, x)) :
    ∃ c : X → P, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) ∧
      (∀ᶠ q : P × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ R.ker → c z = 0) := by
  have hbase : E (0, x) = (0, x) := by
    rw [hgraph]
    simp [hzero]
  have ht : ((0 : V), x) ∈ E.target := hbase ▸ E.map_source hsrc
  let c : X → P := fun z => (E.symm (0, z)).1
  have hc : c x = 0 := by
    have he : E.symm (0, x) = (0, x) := by
      rw [← hbase, E.left_inv hsrc]
    exact congrArg Prod.fst he
  have hs : ContDiffAt ℝ ∞ (fun z : X => ((0 : V), z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcs : ContDiffAt ℝ ∞ c x := (hinv.comp (f := fun z : X => ((0 : V), z)) x hs).fst
  have hnear : ∀ᶠ z in 𝓝 x, ((0 : V), z) ∈ E.target :=
    hs.continuousAt.preimage_mem_nhds (E.open_target.mem_nhds ht)
  have hslice : ∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker := by
    filter_upwards [hnear] with z hz
    have he := E.right_inv hz
    rw [hgraph] at he
    have hz' : (E.symm (0, z)).2 = z := congrArg Prod.snd he
    have hfirst : R (G (c z) (E.symm (0, z)).2 - x) = 0 := congrArg Prod.fst he
    rw [hz'] at hfirst
    exact hfirst
  have huniq : ∀ᶠ q : P × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2 := by
    filter_upwards [E.open_source.mem_nhds hsrc] with q hq
    intro hk
    have hrow : R (G q.1 q.2 - x) = 0 := hk
    have he : E q = (0, q.2) := by rw [hgraph, hrow]
    have hi : E.symm (0, q.2) = q := by rw [← he, E.left_inv hq]
    exact (congrArg Prod.fst hi).symm
  refine ⟨c, hc, hcs, hslice, huniq, ?_⟩
  have hi : Tendsto (fun z : X => ((0 : P), z)) (𝓝 x) (𝓝 (0, x)) :=
    (show Continuous (fun z : X => ((0 : P), z)) from
      continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hi.eventually huniq] with z hz
  intro hk
  have hg : G 0 z - x ∈ R.ker := by rw [hzero]; exact hk
  exact (hz hg).symm

end

theorem a_single_invertible_orbit_test_gives_the_unique_smooth_local_slice :
    ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∃ c : X → P, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) ∧
      (∀ᶠ q : P × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ R.ker → c z = 0) := by
  intro P X V _ _ _ _ _ _ _ _ _ G x U R e hzero hg horbit he
  let g : P × X → X := fun q => G q.1 q.2
  let D := fderiv ℝ g (0, x)
  have hd : HasFDerivAt g D (0, x) :=
    (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hact := actionDifferential G x U hzero horbit D hd
  have hrow (p : P) (z : X) : R (D (p, z)) = e p + R z := by
    rw [hact, map_add, he]
  obtain ⟨T, hT⟩ := triangularDifferential G x R e D hd hrow
  let F : P × X → V × X := fun q => (R (G q.1 q.2 - x), q.2)
  have hF : ContDiffAt ℝ ∞ F (0, x) := by
    have hr : ContDiff ℝ ∞ (fun q : P × X => R (G q.1 q.2 - x)) :=
      R.contDiff.comp (hg.sub (contDiff_const (c := x)))
    exact (hr.prodMk (ContinuousLinearMap.snd ℝ P X).contDiff).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let E := hF.toOpenPartialHomeomorph F (f' := T) hT hn
  have hs : ((0 : P), x) ∈ E.source :=
    hF.mem_toOpenPartialHomeomorph_source (f' := T) hT hn
  have hinv : ContDiffAt ℝ ∞ E.symm (F (0, x)) :=
    hF.to_localInverse (f' := T) hT hn
  have hbase : F (0, x) = (0, x) := by simp [F, hzero]
  rw [hbase] at hinv
  exact sliceFromChart G x R hzero E (fun _ => rfl) hs hinv

private theorem checkedExpected :
  ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∃ c : X → P, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) ∧
      (∀ᶠ q : P × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ R.ker → c z = 0) := a_single_invertible_orbit_test_gives_the_unique_smooth_local_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
