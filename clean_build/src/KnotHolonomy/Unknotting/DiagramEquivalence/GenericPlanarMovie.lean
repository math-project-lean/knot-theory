import KnotHolonomy.Unknotting.DiagramEquivalence.helperPlanarMovieJets
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricSardRestricted

/-!
# Genuine generic conditions for projected smooth movies

All tests below are functions of the actual angular derivatives of the actual
endpoint-fixed 144-parameter perturbation. Parameter submersivity is derived
from the proved simultaneous jet CLM. These conditions are not asserted to be
Reidemeister moves or local move normal forms.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie
open PlanarMovieJets

/-- Projection to one actual planar jet entry. -/
def select {n : ℕ} (j : Fin n) (k : Fin 4) : JetData n →L[ℝ] Plane :=
  (ContinuousLinearMap.proj k : (Fin 4 → Plane) →L[ℝ] Plane).comp
    (ContinuousLinearMap.proj j : JetData n →L[ℝ] (Fin 4 → Plane))

def detPlane (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def detLeftCLM (v : Plane) : Plane →L[ℝ] ℝ :=
  v 1 • ContinuousLinearMap.proj 0 - v 0 • ContinuousLinearMap.proj 1

def detRightCLM (u : Plane) : Plane →L[ℝ] ℝ :=
  u 0 • ContinuousLinearMap.proj 1 - u 1 • ContinuousLinearMap.proj 0

section Determinant
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def detTest (u v : D →L[ℝ] Plane) (d : D) : ℝ := detPlane (u d) (v d)

def detTestDiff (u v : D →L[ℝ] Plane) (d : D) : D →L[ℝ] ℝ :=
  (detLeftCLM (v d)).comp u + (detRightCLM (u d)).comp v

theorem detTest_contDiff (u v : D →L[ℝ] Plane) : ContDiff ℝ ∞ (detTest u v) :=
  (((ContinuousLinearMap.proj 0).comp u).contDiff.mul
    ((ContinuousLinearMap.proj 1).comp v).contDiff).sub
    (((ContinuousLinearMap.proj 1).comp u).contDiff.mul
      ((ContinuousLinearMap.proj 0).comp v).contDiff)

theorem detTest_hasFDerivAt (u v : D →L[ℝ] Plane) (d : D) :
    HasFDerivAt (detTest u v) (detTestDiff u v d) d := by
  convert (((ContinuousLinearMap.proj 0).comp u).hasFDerivAt.mul
    ((ContinuousLinearMap.proj 1).comp v).hasFDerivAt).sub
    (((ContinuousLinearMap.proj 1).comp u).hasFDerivAt.mul
      ((ContinuousLinearMap.proj 0).comp v).hasFDerivAt) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    simp [detTestDiff, detLeftCLM, detRightCLM, ContinuousLinearMap.comp_apply]
    ring
end Determinant

/-- Varying the second vector changes the determinant arbitrarily when the first is nonzero. -/
theorem detRightCLM_surjective {u : Plane} (hu : u ≠ 0) : Surjective (detRightCLM u) := by
  intro y
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨![ -y / u 1, 0], ?_⟩
    simp [detRightCLM, h0]
    field_simp [h1]
  · refine ⟨![0, y / u 0], ?_⟩
    simp [detRightCLM]
    field_simp [h0]

/-- The RI test is the actual first angular derivative. -/
def riTest : JetData 1 →L[ℝ] Plane := select 0 1

def pairValue : JetData 2 →L[ℝ] Plane := select 0 0 - select 1 0

/-- A double point that is also a singular branch has codimension four. -/
def cuspDoubleTest : JetData 2 →L[ℝ] (Plane × Plane) := pairValue.prod (select 0 1)

/-- The actual coincidence equations at three ordered distinct branches. -/
def tripleTest : JetData 3 →L[ℝ] (Plane × Plane) :=
  (select 0 0 - select 1 0).prod (select 0 0 - select 2 0)

/-- Three independent differences detect a quadruple point. -/
def quadrupleTest : JetData 4 →L[ℝ] (Fin 3 → Plane) :=
  ContinuousLinearMap.pi (fun i => select 0 0 - select i.succ 0)

theorem riTest_surjective : Surjective riTest := by
  intro y
  exact ⟨![![0,y,0,0]], rfl⟩

theorem cuspDoubleTest_surjective : Surjective cuspDoubleTest := by
  intro y
  refine ⟨![![y.1,y.2,0,0],0], ?_⟩
  apply Prod.ext
  · change y.1 - 0 = y.1
    simp
  · rfl

theorem tripleTest_surjective : Surjective tripleTest := by
  intro y
  refine ⟨![0, ![-y.1,0,0,0], ![-y.2,0,0,0]], ?_⟩
  apply Prod.ext <;> simp [tripleTest, select]

theorem quadrupleTest_surjective : Surjective quadrupleTest := by
  intro y
  refine ⟨![0,![-y 0,0,0,0],![-y 1,0,0,0],![-y 2,0,0,0]], ?_⟩
  ext i j
  fin_cases i <;> simp [quadrupleTest, select]

/-- The cusp-degeneracy test uses the actual first, second and third angular derivatives. -/
def cuspTest (d : JetData 1) : Plane × ℝ :=
  (select 0 1 d, detTest (select 0 2) (select 0 3) d)

def cuspDiff (d : JetData 1) : JetData 1 →L[ℝ] (Plane × ℝ) :=
  (select 0 1).prod (detTestDiff (select 0 2) (select 0 3) d)

theorem cuspTest_contDiff : ContDiff ℝ ∞ cuspTest :=
  (select 0 1).contDiff.prodMk (detTest_contDiff _ _)

theorem cuspTest_hasFDerivAt (d : JetData 1) : HasFDerivAt cuspTest (cuspDiff d) d :=
  (select 0 1).hasFDerivAt.prodMk (detTest_hasFDerivAt _ _ d)

theorem cuspTest_fderiv_surjective (d : JetData 1) (hd : d 0 2 ≠ 0) :
    Surjective (fderiv ℝ cuspTest d) := by
  rw [(cuspTest_hasFDerivAt d).fderiv]
  intro y
  obtain ⟨v, hv⟩ := detRightCLM_surjective hd y.2
  refine ⟨![![0,y.1,0,v]], ?_⟩
  apply Prod.ext
  · rfl
  · change detLeftCLM (d 0 3) 0 + detRightCLM (d 0 2) v = y.2
    simpa using hv

/-- The RII tangency test is the actual pair difference and velocity determinant. -/
def riiTest (d : JetData 2) : Plane × ℝ :=
  (pairValue d, detTest (select 0 1) (select 1 1) d)

def riiDiff (d : JetData 2) : JetData 2 →L[ℝ] (Plane × ℝ) :=
  pairValue.prod (detTestDiff (select 0 1) (select 1 1) d)

theorem riiTest_contDiff : ContDiff ℝ ∞ riiTest :=
  pairValue.contDiff.prodMk (detTest_contDiff _ _)

theorem riiTest_hasFDerivAt (d : JetData 2) : HasFDerivAt riiTest (riiDiff d) d :=
  pairValue.hasFDerivAt.prodMk (detTest_hasFDerivAt _ _ d)

theorem riiTest_fderiv_surjective (d : JetData 2) (hd : d 0 1 ≠ 0) :
    Surjective (fderiv ℝ riiTest d) := by
  rw [(riiTest_hasFDerivAt d).fderiv]
  intro y
  obtain ⟨v, hv⟩ := detRightCLM_surjective hd y.2
  refine ⟨![![y.1,0,0,0],![0,v,0,0]], ?_⟩
  apply Prod.ext
  · change y.1 - 0 = y.1
    simp
  · change detLeftCLM (d 1 1) 0 + detRightCLM (d 0 1) v = y.2
    simpa using hv

/-- A tangent pair at an actual triple point has codimension five. -/
def tripleTangentTest (d : JetData 3) : (Plane × Plane) × ℝ :=
  (tripleTest d, detTest (select 0 1) (select 1 1) d)

def tripleTangentDiff (d : JetData 3) : JetData 3 →L[ℝ] ((Plane × Plane) × ℝ) :=
  tripleTest.prod (detTestDiff (select 0 1) (select 1 1) d)

theorem tripleTangentTest_contDiff : ContDiff ℝ ∞ tripleTangentTest :=
  tripleTest.contDiff.prodMk (detTest_contDiff _ _)

theorem tripleTangentTest_hasFDerivAt (d : JetData 3) :
    HasFDerivAt tripleTangentTest (tripleTangentDiff d) d :=
  tripleTest.hasFDerivAt.prodMk (detTest_hasFDerivAt _ _ d)

theorem tripleTangentTest_fderiv_surjective (d : JetData 3) (hd : d 0 1 ≠ 0) :
    Surjective (fderiv ℝ tripleTangentTest d) := by
  rw [(tripleTangentTest_hasFDerivAt d).fderiv]
  intro y
  obtain ⟨v, hv⟩ := detRightCLM_surjective hd y.2
  refine ⟨![0,![-y.1.1,v,0,0],![-y.1.2,0,0,0]], ?_⟩
  apply Prod.ext
  · apply Prod.ext <;> simp [tripleTangentDiff, tripleTest, select]
  · change detLeftCLM (d 1 1) 0 + detRightCLM (d 0 1) v = y.2
    simpa using hv

/-- Evaluate any of the polynomial jet tests on the actual perturbed movie. -/
def test {n : ℕ} {Y : Type*} (T : JetData n → Y) (H : Homotopy)
    (w : Param × AngleConfig n) : Y := T (jets H w)

def domain (n : ℕ) : Set (AngleConfig n) :=
  {x | x.1 ∈ Ioo (0 : ℝ) 1 ∧ Injective (fun j => Circle.exp (x.2 j))}

section TestParameter
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : Homotopy}
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
  (T : JetData n → Y) (hT : ContDiff ℝ ∞ T)

include hH hT in
 theorem test_contDiff : ContDiff ℝ ∞ (test T H) := hT.comp (jets_contDiff hH)

include hH hT in
 theorem test_parameter_surjective (a : Param) (x : AngleConfig n)
    (hx : x ∈ domain n) (hn : n ≤ 6)
    (hTd : Surjective (fderiv ℝ T (jets H (a,x)))) :
    Surjective (fderiv ℝ (fun q => test T H (q,x)) a) := by
  have he : (fun q => test T H (q,x)) = T ∘ (fun q => jets H (q,x)) := rfl
  rw [he, fderiv_comp a (hT.differentiable (by simp) _)
    (jets_parameter_hasFDerivAt hH x a).differentiableAt]
  exact hTd.comp (jets_parameter_surjective hH x a hx.1 hn hx.2)
end TestParameter


/-- Joint relevance guards may involve actual parameter-dependent jets. -/
def relevant {n : ℕ} (g : JetData n → Prop) (H : Homotopy) : Set (Param × AngleConfig n) :=
  {w | w.2 ∈ domain n ∧ g (jets H w)}

/-- The whole exceptional parameter set for one actual projected-movie test. -/
def bad {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : JetData n → Y) (g : JetData n → Prop) (H : Homotopy) : Set Param :=
  {a | ∃ x : AngleConfig n, (a,x) ∈ relevant g H ∧ test T H (a,x) = 0 ∧
    ¬ Surjective (fderiv ℝ (fun y => test T H (a,y)) x)}

theorem bad_null {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (T : JetData n → Y) (hT : ContDiff ℝ ∞ T) (g : JetData n → Prop)
    (hn : n ≤ 6) (hrank : ∀ d, g d → Surjective (fderiv ℝ T d)) :
    (addHaar : Measure Param) (bad T g H) = 0 := by
  apply addHaar_bad_parameters_restricted_eq_zero_of_parameter_surjective
    (ν := (addHaar : Measure Param)) (test_contDiff hH T hT)
  intro a x hx _
  exact test_parameter_surjective hH T hT a x hx.1 hn (hrank _ hx.2)

/-- Seven actual exceptional sets are excluded by one finite null union. -/
def badUnion (H : Homotopy) : Set Param :=
  bad riTest (fun _ => True) H ∪
  (bad cuspTest (fun d => d 0 2 ≠ 0) H ∪
  (bad riiTest (fun d => d 0 1 ≠ 0 ∧ d 1 1 ≠ 0) H ∪
  (bad cuspDoubleTest (fun _ => True) H ∪
  (bad tripleTest (fun _ => True) H ∪
  (bad tripleTangentTest (fun d => d 0 1 ≠ 0 ∧ d 1 1 ≠ 0) H ∪
   bad quadrupleTest (fun _ => True) H)))))

theorem badUnion_null {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    (addHaar : Measure Param) (badUnion H) = 0 := by
  unfold badUnion
  apply measure_union_null
  · apply bad_null hH riTest riTest.contDiff (fun _ => True) (by norm_num)
    intro d _
    simpa only [ContinuousLinearMap.fderiv] using riTest_surjective
  · apply measure_union_null
    · exact bad_null hH cuspTest cuspTest_contDiff _ (by norm_num) cuspTest_fderiv_surjective
    · apply measure_union_null
      · exact bad_null hH riiTest riiTest_contDiff _ (by norm_num)
          (fun d hd => riiTest_fderiv_surjective d hd.1)
      · apply measure_union_null
        · apply bad_null hH cuspDoubleTest cuspDoubleTest.contDiff (fun _ => True) (by norm_num)
          intro d _
          simpa only [ContinuousLinearMap.fderiv] using cuspDoubleTest_surjective
        · apply measure_union_null
          · apply bad_null hH tripleTest tripleTest.contDiff (fun _ => True) (by norm_num)
            intro d _
            simpa only [ContinuousLinearMap.fderiv] using tripleTest_surjective
          · apply measure_union_null
            · exact bad_null hH tripleTangentTest tripleTangentTest_contDiff _ (by norm_num)
                (fun d hd => tripleTangentTest_fderiv_surjective d hd.1)
            · apply bad_null hH quadrupleTest quadrupleTest.contDiff (fun _ => True) (by norm_num)
              intro d _
              simpa only [ContinuousLinearMap.fderiv] using quadrupleTest_surjective

/-- Zero is a regular value of the actual test on the relevant configurations. -/
def RegularTest {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : JetData n → Y) (g : JetData n → Prop) (H : Homotopy) (a : Param) : Prop :=
  ∀ x ∈ domain n, g (jets H (a,x)) → test T H (a,x) = 0 →
    Surjective (fderiv ℝ (fun y => test T H (a,y)) x)

theorem regularTest_of_not_bad {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : JetData n → Y) (g : JetData n → Prop) {H : Homotopy} {a : Param}
    (ha : a ∉ bad T g H) : RegularTest T g H a := by
  intro x hx hg hz
  by_contra hr
  exact ha ⟨x, ⟨hx,hg⟩, hz, hr⟩

/-- Seven genuine regular-value conditions for the projected perturbed movie.
These fields are proved simultaneously below; they are not hypotheses defining
new free moves or assertions of a local Reidemeister normal form. -/
structure GoodTests (H : Homotopy) (a : Param) : Prop where
  ri_regular : RegularTest riTest (fun _ => True) H a
  cusp_regular : RegularTest cuspTest (fun d => d 0 2 ≠ 0) H a
  rii_regular : RegularTest riiTest (fun d => d 0 1 ≠ 0 ∧ d 1 1 ≠ 0) H a
  cuspDouble_regular : RegularTest cuspDoubleTest (fun _ => True) H a
  triple_regular : RegularTest tripleTest (fun _ => True) H a
  tripleTangent_regular : RegularTest tripleTangentTest (fun d => d 0 1 ≠ 0 ∧ d 1 1 ≠ 0) H a
  quadruple_regular : RegularTest quadrupleTest (fun _ => True) H a

theorem goodTests_of_not_badUnion {H : Homotopy} {a : Param} (ha : a ∉ badUnion H) :
    GoodTests H a := by
  constructor
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inl h))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inl h)))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inr (Or.inl h))))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact regularTest_of_not_bad _ _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- All seven conditions hold for a dense set of actual perturbation coefficients. -/
theorem dense_goodTests {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    Dense {a : Param | GoodTests H a} := by
  have hd : Dense (badUnion H)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (badUnion_null hH))
  exact hd.mono (fun _ ha => goodTests_of_not_badUnion ha)

theorem exists_goodTests {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ∃ a : Param, GoodTests H a := (dense_goodTests hH).nonempty

private theorem not_surjective_of_finrank_lt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X < Module.finrank ℝ Y) (L : X →L[ℝ] Y) : ¬ Surjective L := by
  intro hL
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) hL)

/-- A regular zero cannot occur when the actual test codimension exceeds the configuration dimension. -/
theorem regularTest_noZero {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {T : JetData n → Y} {g : JetData n → Prop}
    {H : Homotopy} {a : Param} (h : RegularTest T g H a)
    (hdim : Module.finrank ℝ (AngleConfig n) < Module.finrank ℝ Y)
    (x : AngleConfig n) (hx : x ∈ domain n) (hg : g (jets H (a,x))) :
    test T H (a,x) ≠ 0 := fun hz => not_surjective_of_finrank_lt hdim _ (h x hx hg hz)

theorem GoodTests.no_cusp_degeneracy {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 1) (hx : x ∈ domain 1) (hv : jets H (a,x) 0 2 ≠ 0) :
    test cuspTest H (a,x) ≠ 0 :=
  regularTest_noZero h.cusp_regular (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx hv

theorem GoodTests.no_cusp_double {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 2) (hx : x ∈ domain 2) : test cuspDoubleTest H (a,x) ≠ 0 :=
  regularTest_noZero h.cuspDouble_regular (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx trivial

theorem GoodTests.no_tangent_triple {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 3) (hx : x ∈ domain 3)
    (hv : jets H (a,x) 0 1 ≠ 0 ∧ jets H (a,x) 1 1 ≠ 0) :
    test tripleTangentTest H (a,x) ≠ 0 :=
  regularTest_noZero h.tripleTangent_regular
    (by norm_num [AngleConfig, Plane, Module.finrank_prod]) x hx hv

theorem GoodTests.no_quadruple {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 4) (hx : x ∈ domain 4) : test quadrupleTest H (a,x) ≠ 0 :=
  regularTest_noZero h.quadruple_regular (by norm_num [AngleConfig, Plane, Module.finrank_prod, Module.finrank_pi_fintype]) x hx trivial


/-- The actual planar projection of the actual spatial perturbation. -/
def planeFamily (H : Homotopy) (a : Param) (t : ℝ) (z : Circle) : Plane :=
  PlanarLift.projection (perturb H a t z)

@[simp] theorem planeJet_zero (H : Homotopy) (a : Param) (t θ : ℝ) :
    planeJet H 0 (a,(t,θ)) = planeFamily H a t (Circle.exp θ) := rfl

/-- RI regularity forces a nonzero actual second angular derivative: otherwise
the angular direction would lie in the kernel of a surjective square differential. -/
theorem GoodTests.ri_second_ne_zero {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (x : AngleConfig 1) (hx : x ∈ domain 1)
    (hz : test riTest H (a,x) = 0) : jets H (a,x) 0 2 ≠ 0 := by
  let f : AngleConfig 1 → Plane := fun y => test riTest H (a,y)
  have hf : ContDiff ℝ ∞ f :=
    (test_contDiff hH riTest riTest.contDiff).comp (contDiff_const.prodMk contDiff_id)
  have hs : Surjective (fderiv ℝ f x) := h.ri_regular x hx trivial hz
  have hi : Injective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by norm_num [AngleConfig, Plane, Module.finrank_prod])
      (f := (fderiv ℝ f x).toLinearMap)).mpr hs
  have hpath : HasDerivAt (fun s : ℝ => (x.1, fun _ : Fin 1 => s))
      (0, fun _ => 1) (x.2 0) :=
    (hasDerivAt_const (x.2 0) x.1).prodMk
      (hasDerivAt_pi.mpr (fun _ => hasDerivAt_id (x.2 0)))
  have heval : (x.1, fun _ : Fin 1 => x.2 0) = x := by
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg x.2 (Subsingleton.elim (0 : Fin 1) i)
  have hd := (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (x.2 0) hpath heval.symm
  have hcol : fderiv ℝ f x (0, fun _ => 1) = jets H (a,x) 0 2 :=
    hd.unique (planeJet_hasDerivAt hH 1 a x.1 (x.2 0))
  intro hv
  have hk : fderiv ℝ f x (0, fun _ => 1) = fderiv ℝ f x 0 := by
    rw [hcol, hv, map_zero]
  have he := congrArg (fun y : AngleConfig 1 => y.2 0) (hi hk)
  norm_num at he

/-- Every actual RI zero is an ordinary cusp in its spatial 2/3-jet: the
second and third angular derivatives have nonzero determinant. -/
theorem GoodTests.cusp_nondegenerate {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (x : AngleConfig 1) (hx : x ∈ domain 1)
    (hz : test riTest H (a,x) = 0) :
    detPlane (jets H (a,x) 0 2) (jets H (a,x) 0 3) ≠ 0 := by
  intro hd
  apply h.no_cusp_degeneracy x hx (h.ri_second_ne_zero hH x hx hz)
  exact Prod.ext hz hd

/-- Actual double points never contain a singular first branch. -/
theorem GoodTests.double_first_velocity_ne_zero {H : Homotopy} {a : Param}
    (h : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hp : pairValue (jets H (a,x)) = 0) : jets H (a,x) 0 1 ≠ 0 := by
  intro hv
  exact h.no_cusp_double x hx (Prod.ext hp hv)

/-- Actual double points never contain a singular second branch either. -/
theorem GoodTests.double_second_velocity_ne_zero {H : Homotopy} {a : Param}
    (h : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hp : pairValue (jets H (a,x)) = 0) : jets H (a,x) 1 1 ≠ 0 := by
  let y : AngleConfig 2 := (x.1, fun i => x.2 i.rev)
  have hy : y ∈ domain 2 := ⟨hx.1, hx.2.comp Fin.rev_injective⟩
  have hp' : pairValue (jets H (a,y)) = 0 := by
    change planeJet H 0 (a,(x.1,x.2 1)) - planeJet H 0 (a,(x.1,x.2 0)) = 0
    change planeJet H 0 (a,(x.1,x.2 0)) - planeJet H 0 (a,(x.1,x.2 1)) = 0 at hp
    exact sub_eq_zero.mpr (sub_eq_zero.mp hp).symm
  exact h.double_first_velocity_ne_zero y hy hp'

/-- Every actual RII test zero is regular; the branch-velocity guards follow
from the independently excluded cusp-on-double locus. -/
theorem GoodTests.rii_regular_at_zero {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    Surjective (fderiv ℝ (fun y => test riiTest H (a,y)) x) := by
  have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
  exact h.rii_regular x hx ⟨h.double_first_velocity_ne_zero x hx hp,
    h.double_second_velocity_ne_zero x hx hp⟩ hz

/-- At every actual ordered triple point the first two branch velocities are
transverse. Reordering the three distinct nodes gives every pair. -/
theorem GoodTests.triple_pair_transverse {H : Homotopy} {a : Param} (h : GoodTests H a)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0) :
    detPlane (jets H (a,x) 0 1) (jets H (a,x) 1 1) ≠ 0 := by
  let y : AngleConfig 2 := (x.1, fun i => x.2 i.castSucc)
  have hy : y ∈ domain 2 := ⟨hx.1, hx.2.comp (Fin.castSucc_injective 2)⟩
  have hp : pairValue (jets H (a,y)) = 0 := congrArg Prod.fst hz
  have hv : jets H (a,x) 0 1 ≠ 0 ∧ jets H (a,x) 1 1 ≠ 0 :=
    ⟨h.double_first_velocity_ne_zero y hy hp, h.double_second_velocity_ne_zero y hy hp⟩
  intro hd
  exact h.no_tangent_triple x hx hv (Prod.ext hz hd)

end KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie



