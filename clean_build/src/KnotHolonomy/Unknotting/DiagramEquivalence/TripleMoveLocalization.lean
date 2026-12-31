import KnotHolonomy.Unknotting.DiagramEquivalence.TripleBranchNormalForm
import KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves

/-!
# From actual generic triple events toward the fixed RIII generator

The first bridge evaluates the genuine projected movie and its actual angular
jets. Source/time translation and the square test Jacobian provide every input
to the proved full ordinary triple normal form. Cutoff/collar localization is
kept as a later construction rather than assumed in a move certificate.
-/

noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleMoveLocalization
open PlanarMovieJets GenericPlanarMovie TripleNormalForms TripleBranchNormalForm

/-- The actual three angular branches of the actual projected movie, centered
at the selected triple event and its actual common planar value. -/
def eventBranch (H : Homotopy) (a : Param) (x : AngleConfig 3) (i : Fin 3)
    (p : ℝ × ℝ) : PlanarMovieJets.Plane :=
  planeFamily H a (x.1 + p.1) (Circle.exp (x.2 i + p.2)) -
    planeFamily H a x.1 (Circle.exp (x.2 0))

/-- The zeroth angular jet is literally the projected movie used above. -/
theorem eventBranch_eq_planeJet (H : Homotopy) (a : Param) (x : AngleConfig 3)
    (i : Fin 3) (p : ℝ × ℝ) :
    eventBranch H a x i p = planeJet H 0 (a, (x.1 + p.1, x.2 i + p.2)) -
      planeJet H 0 (a, (x.1, x.2 0)) := rfl

theorem eventBranch_smooth {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 3) (i : Fin 3) : ContDiff ℝ ∞ (eventBranch H a x i) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    planeJet H 0 (a, (x.1 + p.1, x.2 i + p.2)) - planeJet H 0 (a, (x.1, x.2 0)))
  exact ((planeJet_contDiff hH 0).comp
    (contDiff_const.prodMk ((contDiff_const.add contDiff_fst).prodMk
      (contDiff_const.add contDiff_snd)))).sub contDiff_const

/-- The tangent of the centered branch is the actual first angular jet,
proved by differentiating the translated source parameter. -/
theorem eventBranch_velocity {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 3) (i : Fin 3) :
    branchVelocity (eventBranch H a x i) = jets H (a, x) i 1 := by
  have hshift : HasDerivAt (fun s : ℝ => x.2 i + s) 1 0 := by
    simpa [Pi.add_def] using! (hasDerivAt_const (0 : ℝ) (x.2 i)).add (hasDerivAt_id 0)
  have hd := (planeJet_hasDerivAt hH 0 a x.1 (x.2 i)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hshift (by simp)
  have hbranch : HasDerivAt (fun s : ℝ => eventBranch H a x i (0, s))
      (jets H (a, x) i 1) 0 := by
    simpa only [eventBranch_eq_planeJet, add_zero, Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, jets] using!
        hd.sub_const (planeJet H 0 (a, (x.1, x.2 0)))
  exact (branch_hasDerivAt (eventBranch_smooth hH a x i)).unique hbranch

/-- The actual triple test is the pair of differences of actual projected values. -/
theorem triple_test_values (H : Homotopy) (a : Param) (x : AngleConfig 3) :
    test tripleTest H (a, x) =
      (planeFamily H a x.1 (Circle.exp (x.2 0)) - planeFamily H a x.1 (Circle.exp (x.2 1)),
        planeFamily H a x.1 (Circle.exp (x.2 0)) - planeFamily H a x.1 (Circle.exp (x.2 2))) := rfl

/-- The zero test supplies all three actual basepoint equalities. -/
theorem triple_values_eq_base {H : Homotopy} {a : Param} {x : AngleConfig 3}
    (hz : test tripleTest H (a, x) = 0) :
    ∀ i : Fin 3, planeFamily H a x.1 (Circle.exp (x.2 i)) =
      planeFamily H a x.1 (Circle.exp (x.2 0)) := by
  rw [triple_test_values] at hz
  have h01 : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp (congrArg Prod.fst hz)
  have h02 : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 2)) := sub_eq_zero.mp (congrArg Prod.snd hz)
  intro i
  fin_cases i
  · rfl
  · exact h01.symm
  · exact h02.symm

theorem eventBranch_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    (hz : test tripleTest H (a, x) = 0) (i : Fin 3) : eventBranch H a x i (0, 0) = 0 := by
  simp [eventBranch, triple_values_eq_base hz i]

/-- Reordering actual source nodes preserves the original relevance domain. -/
def permConfig (x : AngleConfig 3) (π : Equiv.Perm (Fin 3)) : AngleConfig 3 :=
  (x.1, fun i => x.2 (π i))

theorem permConfig_mem {x : AngleConfig 3} (hx : x ∈ domain 3) (π : Equiv.Perm (Fin 3)) :
    permConfig x π ∈ domain 3 := ⟨hx.1, hx.2.comp π.injective⟩

theorem permConfig_triple_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    (hz : test tripleTest H (a, x) = 0) (π : Equiv.Perm (Fin 3)) :
    test tripleTest H (a, permConfig x π) = 0 := by
  rw [triple_test_values]
  simp only [permConfig, triple_values_eq_base hz]
  simp

/-- An actual finite permutation can put any ordered distinct pair first. -/
theorem exists_perm_pair (i j : Fin 3) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have he0 : e 0 = i := Equiv.swap_apply_left _ _
  have hne : i ≠ e 1 := by
    intro h
    have heq : e 0 = e 1 := he0.trans h
    have hz := e.injective heq
    norm_num at hz
  let π := e.trans (Equiv.swap (e 1) j)
  refine ⟨π, ?_, ?_⟩
  · change Equiv.swap (e 1) j (e 0) = i
    rw [he0]
    exact Equiv.swap_apply_of_ne_of_ne hne hij
  · exact Equiv.swap_apply_left _ _

/-- A nonzero actual two-dimensional determinant gives linear independence. -/
theorem pair_independent_of_det {v w : PlanarMovieJets.Plane} (hd : detPlane v w ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  rw [linearIndependent_fin2]
  change w ≠ 0 ∧ ∀ c : ℝ, c • w ≠ v
  constructor
  · intro hw
    apply hd
    simp [detPlane, hw]
  · intro c hc
    apply hd
    rw [← hc]
    simp [detPlane]
    ring

/-- Every pair of actual centered event-branch tangents is independent, by
applying the genuine generic triple-tangency exclusion to reordered nodes. -/
theorem eventBranch_pairwise_independent {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) {x : AngleConfig 3}
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0)
    (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent ℝ ![branchVelocity (eventBranch H a x i), branchVelocity (eventBranch H a x j)] := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_pair i j hij
  have hd := hg.triple_pair_transverse (permConfig x π) (permConfig_mem hx π) (permConfig_triple_zero hz π)
  rw [eventBranch_velocity hH, eventBranch_velocity hH]
  apply pair_independent_of_det
  simpa only [jets, permConfig, hπ0, hπ1] using hd

/-- The actual ordered four source/time coordinates as a continuous linear
isomorphism to the generic test's `AngleConfig 3`. -/
def tripleSourceEquiv : (ℝ × (ℝ × (ℝ × ℝ))) ≃L[ℝ] AngleConfig 3 :=
  ({ toFun := fun p => (p.1, ![p.2.1, p.2.2.1, p.2.2.2])
     invFun := fun x => (x.1, (x.2 0, (x.2 1, x.2 2)))
     left_inv := by intro p; rfl
     right_inv := by
       intro x
       apply Prod.ext
       · rfl
       · funext i
         fin_cases i <;> rfl
     map_add' := by
       intro p q
       apply Prod.ext
       · rfl
       · funext i
         fin_cases i <;> rfl
     map_smul' := by
       intro c p
       apply Prod.ext
       · rfl
       · funext i
         fin_cases i <;> rfl } :
       (ℝ × (ℝ × (ℝ × ℝ))) ≃ₗ[ℝ] AngleConfig 3).toContinuousLinearEquiv

@[simp] theorem tripleSourceEquiv_apply (p : ℝ × (ℝ × (ℝ × ℝ))) :
    tripleSourceEquiv p = (p.1, ![p.2.1, p.2.2.1, p.2.2.2]) := rfl

/-- Actual affine translation of the original event's time and three angles. -/
def affineConfig (x : AngleConfig 3) (p : ℝ × (ℝ × (ℝ × ℝ))) : AngleConfig 3 :=
  x + tripleSourceEquiv p

theorem affineConfig_apply (x : AngleConfig 3) (p : ℝ × (ℝ × (ℝ × ℝ))) :
    affineConfig x p = (x.1 + p.1,
      ![x.2 0 + p.2.1, x.2 1 + p.2.2.1, x.2 2 + p.2.2.2]) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

@[simp] theorem affineConfig_zero (x : AngleConfig 3) : affineConfig x 0 = x := by
  simp [affineConfig]

theorem affineConfig_hasFDerivAt (x : AngleConfig 3) :
    HasFDerivAt (affineConfig x) (tripleSourceEquiv :
      (ℝ × (ℝ × (ℝ × ℝ))) →L[ℝ] AngleConfig 3) 0 :=
  tripleSourceEquiv.hasFDerivAt.const_add x

/-- Common-base subtraction cancels exactly in both actual pair differences. -/
theorem triple_test_affine (H : Homotopy) (a : Param) (x : AngleConfig 3)
    (p : ℝ × (ℝ × (ℝ × ℝ))) :
    test tripleTest H (a, affineConfig x p) =
      tripleDifference (eventBranch H a x 0) (eventBranch H a x 1) (eventBranch H a x 2) p := by
  rw [triple_test_values, affineConfig_apply]
  apply Prod.ext <;> dsimp [tripleDifference, eventBranch] <;> abel

/-- The original genuine Sard-regular triple test supplies injectivity of the
actual triple-difference Jacobian of the translated event branches. -/
theorem eventBranch_triple_jacobian_injective {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) {x : AngleConfig 3}
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    Injective (fderiv ℝ (tripleDifference (eventBranch H a x 0)
      (eventBranch H a x 1) (eventBranch H a x 2)) (0, 0)) := by
  let f : AngleConfig 3 → PlanarMovieJets.Plane × PlanarMovieJets.Plane := fun y => test tripleTest H (a, y)
  have hf : ContDiff ℝ ∞ f := (test_contDiff hH tripleTest tripleTest.contDiff).comp
    (contDiff_const.prodMk contDiff_id)
  have hsurj : Surjective (fderiv ℝ f x) := hg.triple_regular x hx trivial hz
  have hinj : Injective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by norm_num [AngleConfig, PlanarMovieJets.Plane, PlanarLift.Plane,
        Module.finrank_prod, Module.finrank_pi_fintype])
      (f := (fderiv ℝ f x).toLinearMap)).mpr hsurj
  have hfAt : HasFDerivAt f (fderiv ℝ f x) (affineConfig x 0) := by
    rw [affineConfig_zero]
    exact (hf.differentiable (by simp) x).hasFDerivAt
  have hd := hfAt.comp 0 (affineConfig_hasFDerivAt x)
  have he : tripleDifference (eventBranch H a x 0) (eventBranch H a x 1) (eventBranch H a x 2) =
      f ∘ affineConfig x := funext (fun p => (triple_test_affine H a x p).symm)
  change Injective (fderiv ℝ (tripleDifference (eventBranch H a x 0)
    (eventBranch H a x 1) (eventBranch H a x 2)) 0)
  rw [he, hd.fderiv]
  exact hinj.comp tripleSourceEquiv.injective

/-- Every actual ordinary triple supplied by `GoodTests` has the full actual
RIII polynomial germ normal form. All branch hypotheses are proved here from
the genuine projected movie, not supplied as a bridge package. -/
theorem generic_triple_normal_form_with_plane_guard {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      (∀ i, 0 ∈ (S i 0).source) ∧ (0 : PlanarMovieJets.Plane) ∈ (P 0).source ∧
      (∀ i, S i 0 0 = 0) ∧ P 0 0 = (0, 0) ∧
      (∀ᶠ q in 𝓝 ((0, 0) : ℝ × PlanarMovieJets.Plane), q.2 ∈ (P q.1).source) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
        p.2 ∈ (S i p.1).source ∧ eventBranch H a x i p ∈ (P p.1).source ∧
          P p.1 (eventBranch H a x i p) = tripleModel p.1 i (S i p.1 p.2) := by
  apply exists_triple_branch_normal_form_with_plane_guard
    (by norm_num [PlanarMovieJets.Plane, PlanarLift.Plane, Module.finrank_pi_fintype])
    (eventBranch H a x) (eventBranch_smooth hH a x) (eventBranch_zero hz)
  · exact eventBranch_pairwise_independent hH hg hx hz
  · exact eventBranch_triple_jacobian_injective hH hg hx hz

theorem generic_triple_normal_form {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      (∀ i, 0 ∈ (S i 0).source) ∧ (0 : PlanarMovieJets.Plane) ∈ (P 0).source ∧
      (∀ i, S i 0 0 = 0) ∧ P 0 0 = (0, 0) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
        p.2 ∈ (S i p.1).source ∧ eventBranch H a x i p ∈ (P p.1).source ∧
          P p.1 (eventBranch H a x i p) = tripleModel p.1 i (S i p.1 p.2) := by
  obtain ⟨P, S, hP, hS, hS0, hP0, hSz, hPz, _, hm⟩ :=
    generic_triple_normal_form_with_plane_guard hH hg x hx hz
  exact ⟨P, S, hP, hS, hS0, hP0, hSz, hPz, hm⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleMoveLocalization


