import KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Separation of genuine projected-movie events

Disjoint node blocks carry independent actual jets. Products of the previously
proved RI, RII, and triple tests therefore yield six additional Haar-null bad
parameter sets. Their finite union is combined with the original bad union.
No time-event finiteness or local Reidemeister normal form is asserted here.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieSeparation
open PlanarMovieJets GenericPlanarMovie

/-- Restrict the actual jet frame to its first node block. -/
def leftBlock (m n : ℕ) : JetData (m+n) →L[ℝ] JetData m :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (i.castAdd n) :
    JetData (m+n) →L[ℝ] (Fin 4 → Plane)))

/-- Restrict the actual jet frame to its second, disjoint node block. -/
def rightBlock (m n : ℕ) : JetData (m+n) →L[ℝ] JetData n :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (Fin.natAdd m i) :
    JetData (m+n) →L[ℝ] (Fin 4 → Plane)))

@[simp] theorem leftBlock_append {m n : ℕ} (u : JetData m) (v : JetData n) :
    leftBlock m n (Fin.append u v) = u := by
  ext i k j
  exact congrFun (congrFun (Fin.append_left u v i) k) j

@[simp] theorem rightBlock_append {m n : ℕ} (u : JetData m) (v : JetData n) :
    rightBlock m n (Fin.append u v) = v := by
  ext i k j
  exact congrFun (congrFun (Fin.append_right u v i) k) j

/-- Independence of the two genuine jet blocks is proved by an explicit append witness. -/
theorem blocks_surjective (m n : ℕ) : Surjective ((leftBlock m n).prod (rightBlock m n)) := by
  intro y
  exact ⟨Fin.append y.1 y.2, Prod.ext (leftBlock_append _ _) (rightBlock_append _ _)⟩

section BlockTests
variable {m n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual pair of tests on two disjoint blocks of the same time slice. -/
def blockTest (F : JetData m → Y) (G : JetData n → Z) (d : JetData (m+n)) : Y × Z :=
  (F (leftBlock m n d), G (rightBlock m n d))

def blockGuard (g : JetData m → Prop) (h : JetData n → Prop) (d : JetData (m+n)) : Prop :=
  g (leftBlock m n d) ∧ h (rightBlock m n d)

theorem blockTest_contDiff {F : JetData m → Y} {G : JetData n → Z}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (blockTest F G) :=
  (hF.comp (leftBlock m n).contDiff).prodMk (hG.comp (rightBlock m n).contDiff)

/-- Actual independent jet blocks give an actual surjective differential of the product test. -/
theorem blockTest_fderiv_surjective {F : JetData m → Y} {G : JetData n → Z}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (d : JetData (m+n))
    (hL : Surjective (fderiv ℝ F (leftBlock m n d)))
    (hR : Surjective (fderiv ℝ G (rightBlock m n d))) :
    Surjective (fderiv ℝ (blockTest F G) d) := by
  have hd : HasFDerivAt (blockTest F G)
      (((fderiv ℝ F (leftBlock m n d)).comp (leftBlock m n)).prod
        ((fderiv ℝ G (rightBlock m n d)).comp (rightBlock m n))) d :=
    (((hF.differentiable (by simp) _).hasFDerivAt.comp d (leftBlock m n).hasFDerivAt).prodMk
      ((hG.differentiable (by simp) _).hasFDerivAt.comp d (rightBlock m n).hasFDerivAt))
  rw [hd.fderiv]
  intro y
  obtain ⟨u, hu⟩ := hL y.1
  obtain ⟨v, hv⟩ := hR y.2
  refine ⟨Fin.append u v, ?_⟩
  simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    leftBlock_append, rightBlock_append, hu, hv] using (Prod.eta y)
end BlockTests

/-- The nonzero-velocity condition required only for the RII determinant derivative. -/
def riiGuard (d : JetData 2) : Prop := d 0 1 ≠ 0 ∧ d 1 1 ≠ 0

private theorem ri_rank (d : JetData 1) : Surjective (fderiv ℝ riTest d) := by
  simpa only [ContinuousLinearMap.fderiv] using riTest_surjective
private theorem triple_rank (d : JetData 3) : Surjective (fderiv ℝ tripleTest d) := by
  simpa only [ContinuousLinearMap.fderiv] using tripleTest_surjective
private theorem rii_rank (d : JetData 2) (hd : riiGuard d) : Surjective (fderiv ℝ riiTest d) :=
  riiTest_fderiv_surjective d hd.1

def riRiTest := blockTest riTest riTest
def riRiiTest := blockTest riTest riiTest
def riTripleTest := blockTest riTest tripleTest
def riiRiiTest := blockTest riiTest riiTest
def riiTripleTest := blockTest riiTest tripleTest
def tripleTripleTest := blockTest tripleTest tripleTest

def separationBad (H : Homotopy) : Set Param :=
  bad riRiTest (blockGuard (fun _ => True) (fun _ => True)) H ∪
  (bad riRiiTest (blockGuard (fun _ => True) riiGuard) H ∪
  (bad riTripleTest (blockGuard (fun _ => True) (fun _ => True)) H ∪
  (bad riiRiiTest (blockGuard riiGuard riiGuard) H ∪
  (bad riiTripleTest (blockGuard riiGuard (fun _ => True)) H ∪
   bad tripleTripleTest (blockGuard (fun _ => True) (fun _ => True)) H))))

theorem separationBad_null {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    (addHaar : Measure Param) (separationBad H) = 0 := by
  unfold separationBad
  apply measure_union_null
  · exact bad_null hH riRiTest (blockTest_contDiff riTest.contDiff riTest.contDiff) _ (by norm_num)
      (fun d _ => blockTest_fderiv_surjective riTest.contDiff riTest.contDiff d (ri_rank _) (ri_rank _))
  · apply measure_union_null
    · exact bad_null hH riRiiTest (blockTest_contDiff riTest.contDiff riiTest_contDiff) _ (by norm_num)
        (fun d hd => blockTest_fderiv_surjective riTest.contDiff riiTest_contDiff d
          (ri_rank _) (rii_rank _ hd.2))
    · apply measure_union_null
      · exact bad_null hH riTripleTest (blockTest_contDiff riTest.contDiff tripleTest.contDiff) _ (by norm_num)
          (fun d _ => blockTest_fderiv_surjective riTest.contDiff tripleTest.contDiff d
            (ri_rank _) (triple_rank _))
      · apply measure_union_null
        · exact bad_null hH riiRiiTest (blockTest_contDiff riiTest_contDiff riiTest_contDiff) _ (by norm_num)
            (fun d hd => blockTest_fderiv_surjective riiTest_contDiff riiTest_contDiff d
              (rii_rank _ hd.1) (rii_rank _ hd.2))
        · apply measure_union_null
          · exact bad_null hH riiTripleTest (blockTest_contDiff riiTest_contDiff tripleTest.contDiff) _ (by norm_num)
              (fun d hd => blockTest_fderiv_surjective riiTest_contDiff tripleTest.contDiff d
                (rii_rank _ hd.1) (triple_rank _))
          · exact bad_null hH tripleTripleTest (blockTest_contDiff tripleTest.contDiff tripleTest.contDiff) _
              (by norm_num) (fun d _ => blockTest_fderiv_surjective tripleTest.contDiff tripleTest.contDiff d
                (triple_rank _) (triple_rank _))

def badUnion (H : Homotopy) : Set Param := GenericPlanarMovie.badUnion H ∪ separationBad H

theorem badUnion_null {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    (addHaar : Measure Param) (badUnion H) = 0 :=
  measure_union_null (GenericPlanarMovie.badUnion_null hH) (separationBad_null hH)

def leftConfig (m n : ℕ) (x : AngleConfig (m+n)) : AngleConfig m :=
  (x.1, fun i => x.2 (i.castAdd n))
def rightConfig (m n : ℕ) (x : AngleConfig (m+n)) : AngleConfig n :=
  (x.1, fun i => x.2 (Fin.natAdd m i))

theorem leftConfig_mem_domain {m n : ℕ} {x : AngleConfig (m+n)} (hx : x ∈ domain (m+n)) :
    leftConfig m n x ∈ domain m :=
  ⟨hx.1, hx.2.comp (Fin.castAdd_injective m n)⟩

theorem rightConfig_mem_domain {m n : ℕ} {x : AngleConfig (m+n)} (hx : x ∈ domain (m+n)) :
    rightConfig m n x ∈ domain n :=
  ⟨hx.1, hx.2.comp (Fin.natAdd_injective n m)⟩

@[simp] theorem leftBlock_jets {m n : ℕ} (H : Homotopy) (a : Param) (x : AngleConfig (m+n)) :
    leftBlock m n (jets H (a,x)) = jets H (a,leftConfig m n x) := rfl
@[simp] theorem rightBlock_jets {m n : ℕ} (H : Homotopy) (a : Param) (x : AngleConfig (m+n)) :
    rightBlock m n (jets H (a,x)) = jets H (a,rightConfig m n x) := rfl

theorem riiGuard_of_zero {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    riiGuard (jets H (a,x)) := by
  have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
  exact ⟨h.double_first_velocity_ne_zero x hx hp, h.double_second_velocity_ne_zero x hx hp⟩

/-- All six disjoint simultaneity patterns are absent, alongside the genuine base conditions. -/
structure GoodSeparated (H : Homotopy) (a : Param) : Prop where
  base : GoodTests H a
  ri_ri : ∀ x ∈ domain 2, test riRiTest H (a,x) ≠ 0
  ri_rii : ∀ x ∈ domain 3, test riRiiTest H (a,x) ≠ 0
  ri_triple : ∀ x ∈ domain 4, test riTripleTest H (a,x) ≠ 0
  rii_rii : ∀ x ∈ domain 4, test riiRiiTest H (a,x) ≠ 0
  rii_triple : ∀ x ∈ domain 5, test riiTripleTest H (a,x) ≠ 0
  triple_triple : ∀ x ∈ domain 6, test tripleTripleTest H (a,x) ≠ 0

theorem goodSeparated_of_not_badUnion {H : Homotopy} {a : Param} (ha : a ∉ badUnion H) :
    GoodSeparated H a := by
  have hb : GoodTests H a := goodTests_of_not_badUnion (fun h => ha (Or.inl h))
  have hs : a ∉ separationBad H := fun h => ha (Or.inr h)
  have h1 := regularTest_of_not_bad riRiTest (blockGuard (fun _ => True) (fun _ => True))
    (fun h => hs (Or.inl h))
  have h2 := regularTest_of_not_bad riRiiTest (blockGuard (fun _ => True) riiGuard)
    (fun h => hs (Or.inr (Or.inl h)))
  have h3 := regularTest_of_not_bad riTripleTest (blockGuard (fun _ => True) (fun _ => True))
    (fun h => hs (Or.inr (Or.inr (Or.inl h))))
  have h4 := regularTest_of_not_bad riiRiiTest (blockGuard riiGuard riiGuard)
    (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h5 := regularTest_of_not_bad riiTripleTest (blockGuard riiGuard (fun _ => True))
    (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have h6 := regularTest_of_not_bad tripleTripleTest (blockGuard (fun _ => True) (fun _ => True))
    (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact regularTest_noZero h1 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx ⟨trivial,trivial⟩
  · intro x hx hz
    have hg : blockGuard (fun _ => True) riiGuard (jets H (a,x)) :=
      ⟨trivial, riiGuard_of_zero hb _ (rightConfig_mem_domain hx) (congrArg Prod.snd hz)⟩
    exact regularTest_noZero h2 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx hg hz
  · intro x hx
    exact regularTest_noZero h3 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx ⟨trivial,trivial⟩
  · intro x hx hz
    have hg : blockGuard riiGuard riiGuard (jets H (a,x)) :=
      ⟨riiGuard_of_zero hb _ (leftConfig_mem_domain hx) (congrArg Prod.fst hz),
        riiGuard_of_zero hb _ (rightConfig_mem_domain hx) (congrArg Prod.snd hz)⟩
    exact regularTest_noZero h4 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx hg hz
  · intro x hx hz
    have hg : blockGuard (m := 2) (n := 3) riiGuard (fun _ => True) (jets H (a,x)) :=
      ⟨riiGuard_of_zero hb (leftConfig 2 3 x) (leftConfig_mem_domain (m := 2) (n := 3) hx)
          (congrArg Prod.fst hz),trivial⟩
    exact regularTest_noZero h5 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx hg hz
  · intro x hx
    exact regularTest_noZero h6 (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx ⟨trivial,trivial⟩

/-- Base genericity and all six disjoint event-separation conditions hold densely,
by nullity of their one finite union. -/
theorem dense_goodSeparated {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    Dense {a : Param | GoodSeparated H a} := by
  have hd : Dense (badUnion H)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (badUnion_null hH))
  exact hd.mono (fun _ ha => goodSeparated_of_not_badUnion ha)

theorem exists_goodSeparated {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ∃ a : Param, GoodSeparated H a := (dense_goodSeparated hH).nonempty


/-- The actual angular velocity at an actual circle point, independent of a chosen angle lift. -/
def circleVelocity (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) : Plane :=
  deriv (fun s : ℝ => planeFamily H a t (p * Circle.exp s)) 0

theorem circleVelocity_exp {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (t θ : ℝ) :
    circleVelocity H a t (Circle.exp θ) = planeJet H 1 (a,(t,θ)) := by
  have hb : HasDerivAt (fun s => planeFamily H a t (Circle.exp s))
      (planeJet H 1 (a,(t,θ))) (θ+0) := by
    simpa only [planeJet_zero, add_zero] using planeJet_hasDerivAt hH 0 a t θ
  have hp : HasDerivAt (fun s : ℝ => θ+s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add θ
  have hd := hb.scomp (h := fun s : ℝ => θ+s) 0 hp
  have hc : HasDerivAt (fun s : ℝ => planeFamily H a t (Circle.exp θ * Circle.exp s))
      (planeJet H 1 (a,(t,θ))) 0 := by
    convert! hd using 1
    · funext s
      simp only [Function.comp_def, Circle.exp_add]
    · simp
  exact hc.deriv

private theorem exists_angleConfig {n : ℕ} (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin n → Circle) (hi : Injective nodes) :
    ∃ x : AngleConfig n, x ∈ domain n ∧ x.1 = t ∧ ∀ i, Circle.exp (x.2 i) = nodes i := by
  choose θ hθ using fun i => Circle.exp_surjective (nodes i)
  refine ⟨(t,θ), ⟨ht, ?_⟩, rfl, hθ⟩
  intro i j hij
  apply hi
  change Circle.exp (θ i) = Circle.exp (θ j) at hij
  rwa [hθ i, hθ j] at hij

/-- The base no-quadruple theorem holds for actual circle nodes, not angle representatives. -/
theorem no_four_coincident_circle {H : Homotopy} {a : Param} (h : GoodTests H a)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (nodes : Fin 4 → Circle) (hi : Injective nodes)
    (hc : ∀ i, planeFamily H a t (nodes i) = planeFamily H a t (nodes 0)) : False := by
  obtain ⟨x,hx,hxt,hθ⟩ := exists_angleConfig t ht nodes hi
  apply h.no_quadruple x hx
  ext i j
  change planeJet H 0 (a,(x.1,x.2 0)) j - planeJet H 0 (a,(x.1,x.2 i.succ)) j = 0
  rw [planeJet_zero, planeJet_zero, hxt, hθ 0, hθ i.succ, hc i.succ]
  simp

/-- Every actual ordered triple has transverse first two angular velocities. -/
theorem triple_circle_transverse {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 3 → Circle) (hi : Injective nodes)
    (hc : ∀ i, planeFamily H a t (nodes i) = planeFamily H a t (nodes 0)) :
    detPlane (circleVelocity H a t (nodes 0)) (circleVelocity H a t (nodes 1)) ≠ 0 := by
  obtain ⟨x,hx,hxt,hθ⟩ := exists_angleConfig t ht nodes hi
  have hz : test tripleTest H (a,x) = 0 := by
    apply Prod.ext
    · ext j
      change planeJet H 0 (a,(x.1,x.2 0)) j - planeJet H 0 (a,(x.1,x.2 1)) j = 0
      rw [planeJet_zero, planeJet_zero, hxt, hθ 0, hθ 1, hc 1]
      simp
    · ext j
      change planeJet H 0 (a,(x.1,x.2 0)) j - planeJet H 0 (a,(x.1,x.2 2)) j = 0
      rw [planeJet_zero, planeJet_zero, hxt, hθ 0, hθ 2, hc 2]
      simp
  have hd := h.triple_pair_transverse x hx hz
  change detPlane (planeJet H 1 (a,(x.1,x.2 0))) (planeJet H 1 (a,(x.1,x.2 1))) ≠ 0 at hd
  rw [← circleVelocity_exp hH a x.1 (x.2 0), ← circleVelocity_exp hH a x.1 (x.2 1),
    hxt, hθ 0, hθ 1] at hd
  exact hd

/-- A branch belonging to an actual double point cannot be an actual cusp. -/
theorem double_circle_velocity_ne_zero {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p q : Circle} (hpq : p ≠ q) (hc : planeFamily H a t p = planeFamily H a t q) :
    circleVelocity H a t p ≠ 0 := by
  let nodes : Fin 2 → Circle := ![p,q]
  have hi : Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [nodes]
  obtain ⟨x,hx,hxt,hθ⟩ := exists_angleConfig t ht nodes hi
  have hz : pairValue (jets H (a,x)) = 0 := by
    change planeJet H 0 (a,(x.1,x.2 0)) - planeJet H 0 (a,(x.1,x.2 1)) = 0
    rw [planeJet_zero, planeJet_zero, hxt, hθ 0, hθ 1]
    exact sub_eq_zero.mpr hc
  have hv := h.double_first_velocity_ne_zero x hx hz
  change planeJet H 1 (a,(x.1,x.2 0)) ≠ 0 at hv
  rw [← circleVelocity_exp hH a x.1 (x.2 0), hxt, hθ 0] at hv
  exact hv

/-- An actual tangent double pair exhausts its entire image fibre. Any third
point in that fibre would be an actual triple containing a tangent pair. -/
theorem tangent_fiber_pair {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p q : Circle} (hpq : p ≠ q) (hc : planeFamily H a t p = planeFamily H a t q)
    (hd : detPlane (circleVelocity H a t p) (circleVelocity H a t q) = 0)
    (r : Circle) (hr : planeFamily H a t r = planeFamily H a t p) : r = p ∨ r = q := by
  by_contra hn
  have hrp : r ≠ p := fun he => hn (Or.inl he)
  have hrq : r ≠ q := fun he => hn (Or.inr he)
  let nodes : Fin 3 → Circle := ![p,q,r]
  have hi : Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [nodes]
  have hvalues : ∀ i, planeFamily H a t (nodes i) = planeFamily H a t (nodes 0) := by
    intro i
    fin_cases i
    · rfl
    · exact hc.symm
    · exact hr
  exact triple_circle_transverse hH h t ht nodes hi hvalues hd


local instance : DecidableEq Circle := Classical.decEq Circle

/-- These event observations use actual circle points and actual derivatives.
They are not diagram moves or new generators. -/
def CuspEvent (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) : Prop :=
  circleVelocity H a t p = 0

/-- An unordered actual tangent double pair. -/
def TangencyEvent (H : Homotopy) (a : Param) (t : ℝ) (s : Finset Circle) : Prop := by
  classical
  exact ∃ p q, p ≠ q ∧ s = {p,q} ∧ planeFamily H a t p = planeFamily H a t q ∧
    detPlane (circleVelocity H a t p) (circleVelocity H a t q) = 0

/-- An unordered actual triple image fibre with three distinct source points. -/
def TripleEvent (H : Homotopy) (a : Param) (t : ℝ) (s : Finset Circle) : Prop :=
  s.card = 3 ∧ ∃ y : Plane, ∀ p ∈ s, planeFamily H a t p = y

/-- A cusp cannot belong to any actual double pair (transverse or tangent). -/
theorem cusp_not_mem_double {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p q r : Circle} (hpq : p ≠ q) (hc : planeFamily H a t p = planeFamily H a t q)
    (hr : CuspEvent H a t r) : r ∉ ({p,q} : Finset Circle) := by
  classical
  intro hm
  rcases Finset.mem_insert.mp hm with he | he
  · subst r
    exact double_circle_velocity_ne_zero hH h t ht hpq hc hr
  · have he' := Finset.mem_singleton.mp he
    subst r
    exact double_circle_velocity_ne_zero hH h t ht hpq.symm hc.symm hr

private theorem value_eq_of_mem_pair {f : Circle → Plane} {p q r : Circle}
    (hc : f p = f q) (hr : r ∈ ({p,q} : Finset Circle)) : f r = f p := by
  classical
  rcases Finset.mem_insert.mp hr with he | he
  · subst r
    rfl
  · have he' := Finset.mem_singleton.mp he
    subst r
    exact hc.symm

/-- Two tangent double pairs sharing a source node are the same unordered event.
A genuinely new node would create a forbidden tangent triple. -/
theorem overlapping_tangencies_eq {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S T : Finset Circle} (hS : TangencyEvent H a t S) (hT : TangencyEvent H a t T)
    (hinter : (S ∩ T).Nonempty) : S = T := by
  classical
  obtain ⟨p,q,hpq,rfl,hpqv,hpqd⟩ := hS
  obtain ⟨r,s,hrs,rfl,hrsv,hrsd⟩ := hT
  obtain ⟨u,hu⟩ := hinter
  obtain ⟨hupq,hurs⟩ := Finset.mem_inter.mp hu
  have hvalue : planeFamily H a t r = planeFamily H a t p :=
    (value_eq_of_mem_pair hrsv hurs).symm.trans (value_eq_of_mem_pair hpqv hupq)
  have hr : r ∈ ({p,q} : Finset Circle) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      tangent_fiber_pair hH h t ht hpq hpqv hpqd r hvalue
  have hs : s ∈ ({p,q} : Finset Circle) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      tangent_fiber_pair hH h t ht hpq hpqv hpqd s (hrsv.symm.trans hvalue)
  have hsub : ({r,s} : Finset Circle) ⊆ {p,q} := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · subst z
      exact hr
    · have hz' := Finset.mem_singleton.mp hz
      subst z
      exact hs
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq, Finset.card_pair hrs])).symm

/-- Three coincident distinct points exhaust their actual image fibre. A fourth
would contradict the proved no-quadruple condition. This is a spatial-fibre
statement, not a statement of finiteness of event times. -/
theorem fiber_mem_of_three {H : Homotopy} {a : Param} (h : GoodTests H a)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (S : Finset Circle) (hcard : S.card = 3)
    (y : Plane) (hy : ∀ p ∈ S, planeFamily H a t p = y)
    (r : Circle) (hr : planeFamily H a t r = y) : r ∈ S := by
  classical
  by_contra hn
  have hcard4 : Fintype.card ↥(insert r S) = 4 := by
    simp [Finset.card_insert_of_notMem hn, hcard]
  let e : ↥(insert r S) ≃ Fin 4 := Fintype.equivFinOfCardEq hcard4
  let nodes : Fin 4 → Circle := fun i => (e.symm i).val
  have hi : Injective nodes := by
    intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    exact hij
  have hv : ∀ i, planeFamily H a t (nodes i) = y := by
    intro i
    have hm : (e.symm i).val ∈ insert r S := (e.symm i).property
    rcases Finset.mem_insert.mp hm with he | he
    · change planeFamily H a t (e.symm i).val = y
      rw [he]
      exact hr
    · exact hy _ he
  exact no_four_coincident_circle h t ht nodes hi (fun i => (hv i).trans (hv 0).symm)

/-- Two actual triples sharing a source node are the same unordered triple.
If their source supports differed, the common image fibre would have a fourth point. -/
theorem overlapping_triples_eq {H : Homotopy} {a : Param} (h : GoodTests H a)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) {S T : Finset Circle}
    (hS : TripleEvent H a t S) (hT : TripleEvent H a t T)
    (hinter : (S ∩ T).Nonempty) : S = T := by
  classical
  obtain ⟨hSc,y,hy⟩ := hS
  obtain ⟨hTc,z,hz⟩ := hT
  obtain ⟨u,hu⟩ := hinter
  obtain ⟨huS,huT⟩ := Finset.mem_inter.mp hu
  have hyz : y = z := (hy u huS).symm.trans (hz u huT)
  have hsub : T ⊆ S := by
    intro r hr
    exact fiber_mem_of_three h t ht S hSc y hy r ((hz r hr).trans hyz.symm)
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hSc,hTc])).symm

/-- A tangent pair cannot share a source node with a triple. A third point in
its image fibre would already give a forbidden tangent triple. -/
theorem tangency_triple_disjoint {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S T : Finset Circle} (hS : TangencyEvent H a t S) (hT : TripleEvent H a t T) :
    Disjoint S T := by
  classical
  obtain ⟨p,q,hpq,rfl,hpqv,hpqd⟩ := hS
  obtain ⟨hTc,y,hy⟩ := hT
  apply Finset.disjoint_left.mpr
  intro u hupq huT
  have hvalue : y = planeFamily H a t p := (hy u huT).symm.trans (value_eq_of_mem_pair hpqv hupq)
  have hsub : T ⊆ ({p,q} : Finset Circle) := by
    intro r hr
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      tangent_fiber_pair hH h t ht hpq hpqv hpqd r ((hy r hr).trans hvalue)
  have hc := Finset.card_le_card hsub
  rw [hTc, Finset.card_pair hpq] at hc
  norm_num at hc

/-- In particular, an actual cusp cannot be one of the source points of a triple. -/
theorem cusp_not_mem_triple {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) {r : Circle} (hr : CuspEvent H a t r) : r ∉ S := by
  classical
  intro hm
  obtain ⟨hcard,y,hy⟩ := hS
  obtain ⟨q,hq,hqr⟩ := Finset.exists_mem_ne (show 1 < S.card by rw [hcard]; norm_num) r
  exact double_circle_velocity_ne_zero hH h t ht hqr.symm ((hy r hm).trans (hy q hq).symm) hr


/-- Intrinsic actual angular jets at a circle point. -/
def circleJet (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) (n : ℕ) : Plane :=
  iteratedDeriv n (fun s : ℝ => planeFamily H a t (p * Circle.exp s)) 0

theorem planeJet_eq_iteratedDeriv {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (n : ℕ) (a : Param) (t θ : ℝ) :
    planeJet H n (a,(t,θ)) = iteratedDeriv n (fun s => planeFamily H a t (Circle.exp s)) θ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    have he : iteratedDeriv n (fun s => planeFamily H a t (Circle.exp s)) =
        fun s => planeJet H n (a,(t,s)) := funext (fun s => (ih s).symm)
    rw [iteratedDeriv_succ, he]
    exact (planeJet_hasDerivAt hH n a t θ).deriv.symm

theorem circleJet_exp {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (n : ℕ) (a : Param) (t θ : ℝ) :
    circleJet H a t (Circle.exp θ) n = planeJet H n (a,(t,θ)) := by
  have he : (fun s : ℝ => planeFamily H a t (Circle.exp θ * Circle.exp s)) =
      fun s => planeFamily H a t (Circle.exp (θ+s)) := by
    funext s
    rw [Circle.exp_add]
  unfold circleJet
  rw [he]
  have hs := congrFun (iteratedDeriv_comp_const_add n
    (fun s => planeFamily H a t (Circle.exp s)) θ) 0
  calc
    _ = iteratedDeriv n (fun s => planeFamily H a t (Circle.exp s)) θ := by
      simpa only [add_zero] using! hs
    _ = _ := (planeJet_eq_iteratedDeriv hH n a t θ).symm

/-- The intrinsic actual jet frame at any finite ordered circle configuration. -/
def circleFrame {n : ℕ} (H : Homotopy) (a : Param) (t : ℝ) (nodes : Fin n → Circle) : JetData n :=
  fun i k => circleJet H a t (nodes i) k.val

theorem circleFrame_from_angles {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {n : ℕ} (a : Param) (t : ℝ) (nodes : Fin n → Circle) (x : AngleConfig n)
    (hxt : x.1 = t) (hθ : ∀ i, Circle.exp (x.2 i) = nodes i) :
    jets H (a,x) = circleFrame H a t nodes := by
  ext i k j
  have hjet : planeJet H k.val (a,(x.1,x.2 i)) = circleJet H a t (nodes i) k.val := by
    rw [← circleJet_exp hH k.val a x.1 (x.2 i), hxt, hθ i]
  exact congrFun hjet j

/-- Every angular-coordinate exclusion transfers to actual distinct circle nodes. -/
theorem no_circle_test {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {n : ℕ} {Y : Type*} [Zero Y] (T : JetData n → Y) {a : Param}
    (hno : ∀ x ∈ domain n, test T H (a,x) ≠ 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (nodes : Fin n → Circle) (hi : Injective nodes) :
    T (circleFrame H a t nodes) ≠ 0 := by
  obtain ⟨x,hx,hxt,hθ⟩ := exists_angleConfig t ht nodes hi
  intro hz
  apply hno x hx
  change T (jets H (a,x)) = 0
  rw [circleFrame_from_angles hH a t nodes x hxt hθ]
  exact hz

/-- RI + RI at two actual distinct nodes is impossible. -/
theorem GoodSeparated.ri_ri_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 2 → Circle) (hi : Injective nodes) : riRiTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.ri_ri t ht nodes hi

/-- RI + RII on three actual distinct nodes is impossible. -/
theorem GoodSeparated.ri_rii_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 3 → Circle) (hi : Injective nodes) : riRiiTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.ri_rii t ht nodes hi

theorem GoodSeparated.ri_triple_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 4 → Circle) (hi : Injective nodes) : riTripleTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.ri_triple t ht nodes hi

theorem GoodSeparated.rii_rii_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 4 → Circle) (hi : Injective nodes) : riiRiiTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.rii_rii t ht nodes hi

theorem GoodSeparated.rii_triple_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 5 → Circle) (hi : Injective nodes) : riiTripleTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.rii_triple t ht nodes hi

theorem GoodSeparated.triple_triple_circle {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin 6 → Circle) (hi : Injective nodes) : tripleTripleTest (circleFrame H a t nodes) ≠ 0 :=
  no_circle_test hH _ h.triple_triple t ht nodes hi

end KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieSeparation



