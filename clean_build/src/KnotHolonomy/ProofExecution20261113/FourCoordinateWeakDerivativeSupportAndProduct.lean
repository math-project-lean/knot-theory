import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B414:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e28774879b5b_B414_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B414" then
    IO.FS.withFile "B414_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (basis i)

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem direction_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : HasCompactSupport f) : HasCompactSupport (direction i f) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis i)

private abbrev WeakDirection (i : Fin 4) (u g : E4 → Coordinates) : Prop :=
  ∀ φ : E4 → Coordinates, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (g x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (direction i φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (g x) ∂volume4) =
      -(∫ x : E4, inner ℂ (direction i φ x) (u x) ∂volume4)

private abbrev coordTest (ρ : E4 → ℝ) (k : Column) (x : E4) : Coordinates :=
  ρ x • EuclideanSpace.basisFun Column ℂ k

private theorem coordinate_test_smooth (k : Column) {ρ : E4 → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (coordTest ρ k) :=
  hρ.smul contDiff_const

private theorem coordinate_test_tsupport (ρ : E4 → ℝ) (k : Column) :
    tsupport (coordTest ρ k) ⊆ tsupport ρ := by
  apply closure_mono
  intro x hx hzero
  exact hx (by change ρ x • EuclideanSpace.basisFun Column ℂ k = 0; simp [hzero])

private theorem coordinate_test_compact (k : Column) {ρ : E4 → ℝ} (hρ : HasCompactSupport ρ) :
    HasCompactSupport (coordTest ρ k) :=
  hρ.of_isClosed_subset (isClosed_tsupport _) (coordinate_test_tsupport ρ k)

private theorem coordinate_locally_integrable {g : E4 → Coordinates} (hg : MemLp g 2 volume4)
    (k : Column) : LocallyIntegrable (fun x : E4 => inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x))
      volume4 := by
  have hLp : MemLp (fun x : E4 => inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x)) 2 volume4 :=
    (innerSL ℂ (EuclideanSpace.basisFun Column ℂ k)).comp_memLp' hg
  exact hLp.locallyIntegrable (by norm_num)

private theorem weak_support (i : Fin 4) {K : Set E4} {u g : E4 → Coordinates}
    (hK : IsClosed K) (huSupport : Function.support u ⊆ K) (hg : MemLp g 2 volume4)
    (hWeak : WeakDirection i u g) :
    ∃ gK : E4 → Coordinates, (∀ x, gK x = K.indicator g x) ∧ gK =ᵐ[volume4] g ∧
      MemLp gK 2 volume4 ∧ Function.support gK ⊆ K ∧ WeakDirection i u gK := by
  classical
  have hCoord (k : Column) :
      ∀ᵐ x ∂volume4, x ∈ Kᶜ → inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x) = 0 := by
    apply hK.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((coordinate_locally_integrable hg k).locallyIntegrableOn Kᶜ)
    intro ρ hρ hρC hρK
    let φ := coordTest ρ k
    have hφK : tsupport φ ⊆ Kᶜ := (coordinate_test_tsupport ρ k).trans hρK
    have hTerm (x : E4) : inner ℂ (direction i φ x) (u x) = 0 := by
      by_cases hx : x ∈ K
      · have hOut : x ∉ tsupport φ := fun h => (hφK h) hx
        simp only [direction, fderiv_of_notMem_tsupport ℝ hOut, zero_apply, inner_zero_left]
      · have hu0 : u x = 0 := notMem_support.mp (fun h => hx (huSupport h))
        rw [hu0, inner_zero_right]
    have heq := (hWeak φ (coordinate_test_smooth k hρ) (coordinate_test_compact k hρC)).2.2
    simpa only [hTerm, integral_zero, neg_zero, φ, coordTest, inner_smul_left_eq_smul] using heq
  have hForall : ∀ᵐ x ∂volume4, ∀ k : Column,
      x ∈ Kᶜ → inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x) = 0 := by
    simpa only [Filter.eventually_all] using hCoord
  let gK := K.indicator g
  have hAE : gK =ᵐ[volume4] g := by
    filter_upwards [hForall] with x hx
    by_cases hxK : x ∈ K
    · exact Set.indicator_of_mem hxK g
    · have hZero : g x = 0 := by
        apply PiLp.ext
        intro k
        simpa only [EuclideanSpace.basisFun_inner, PiLp.zero_apply] using hx k hxK
      change K.indicator g x = g x
      rw [Set.indicator_of_notMem hxK, hZero]
  have hSupport : Function.support gK ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (Set.indicator_of_notMem hxK g)
  refine ⟨gK, fun _ => rfl, hAE, hg.ae_eq hAE.symm, hSupport, ?_⟩
  intro φ hφ hφC
  obtain ⟨hLeft, hRight, hEq⟩ := hWeak φ hφ hφC
  have hAgree : (fun x => inner ℂ (φ x) (g x)) =ᵐ[volume4]
      (fun x => inner ℂ (φ x) (gK x)) :=
    hAE.symm.mono fun x hx => congrArg (inner ℂ (φ x)) hx
  exact ⟨hLeft.congr hAgree, hRight, (integral_congr_ae hAgree).symm.trans hEq⟩

private theorem weak_unique (i : Fin 4) {u g g' : E4 → Coordinates}
    (hg : MemLp g 2 volume4) (hg' : MemLp g' 2 volume4)
    (hw : WeakDirection i u g) (hw' : WeakDirection i u g') : g =ᵐ[volume4] g' := by
  have hCoord (k : Column) :
      (fun x : E4 => inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x)) =ᵐ[volume4]
        (fun x : E4 => inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g' x)) := by
    apply ae_eq_of_integral_contDiff_smul_eq (coordinate_locally_integrable hg k)
      (coordinate_locally_integrable hg' k)
    intro ρ hρ hρC
    let φ := coordTest ρ k
    have hφ := coordinate_test_smooth k hρ
    have hφC := coordinate_test_compact k hρC
    have heq := (hw φ hφ hφC).2.2.trans (hw' φ hφ hφC).2.2.symm
    simpa only [φ, coordTest, inner_smul_left_eq_smul] using heq
  have hAll : ∀ᵐ x ∂volume4, ∀ k : Column,
      inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g x) =
        inner ℂ (EuclideanSpace.basisFun Column ℂ k) (g' x) := by
    simp only [Filter.eventually_all]
    intro k
    filter_upwards [hCoord k] with x hx
    exact hx
  filter_upwards [hAll] with x hx
  apply PiLp.ext
  intro k
  simpa only [EuclideanSpace.basisFun_inner] using hx k

run_cmd recordBoundary "EXACT_WEAK_DERIVATIVE_SUPPORT_AND_UNIQUENESS_READY"

private def adjointReal : Operator →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
  (ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ).comp
    (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap

private abbrev adjointApply (T : E4 → Operator) (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  (T x).adjoint (φ x)

private theorem adjoint_apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjointApply T φ) :=
  (adjointReal.contDiff.comp hT).clm_apply hφ

private theorem adjoint_apply_compact (T : E4 → Operator) {φ : E4 → Coordinates}
    (hφ : HasCompactSupport φ) : HasCompactSupport (adjointApply T φ) := by
  apply hφ.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  by_contra hNot
  exact hx (by
    change (T x).adjoint (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hNot, map_zero])

private theorem adjoint_apply_direction (k : Fin 4) {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    direction k (adjointApply T φ) x =
      adjointApply (direction k T) φ x + adjointApply T (direction k φ) x := by
  have hLine :
      HasFDerivAt (fun y => adjointReal (T y)) (adjointReal.comp (fderiv ℝ T x)) x :=
    adjointReal.hasFDerivAt.comp x (hT.differentiable (by simp) x).hasFDerivAt
  have hProduct := hLine.clm_apply (hφ.differentiable (by simp) x).hasFDerivAt
  have hRead := congrArg (fun L : E4 →L[ℝ] Coordinates => L (basis k)) hProduct.fderiv
  change direction k (adjointApply T φ) x =
    adjointApply T (direction k φ) x + adjointApply (direction k T) φ x at hRead
  exact hRead.trans (add_comm _ _)

private theorem compact_coefficient_memLp {a : E4 → Operator} (ha : ContDiff ℝ ∞ a)
    (haC : HasCompactSupport a) {u : E4 → Coordinates} (hu : MemLp u 2 volume4) :
    MemLp (fun x : E4 => a x (u x)) 2 volume4 := by
  obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
  have hApply : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun x : E4 => a x (u x)) volume4 :=
    hApply.comp_aestronglyMeasurable
      (ha.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  apply hu.of_le_mul (c := M) hMeas
  exact Eventually.of_forall fun x =>
    ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

private theorem inner_integrable {v u : E4 → Coordinates} (hv : MemLp v 2 volume4)
    (hu : MemLp u 2 volume4) :
    Integrable (fun x : E4 => inner ℂ (v x) (u x)) volume4 := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hv.toLp v) (hu.toLp u)).congr
  filter_upwards [hv.coeFn_toLp, hu.coeFn_toLp] with x hx hy
  change inner ℂ ((hv.toLp v) x) ((hu.toLp u) x) = _
  rw [hx, hy]

run_cmd recordBoundary "EXACT_ADJOINT_TEST_AND_L2_PRODUCT_ESTIMATES_READY"

private theorem weak_product (i : Fin 4) (a : E4 → Operator) (u g : E4 → Coordinates)
    (ha : ContDiff ℝ ∞ a) (haC : HasCompactSupport a)
    (hu : MemLp u 2 volume4) (hg : MemLp g 2 volume4) (hw : WeakDirection i u g) :
    let v := fun x : E4 => a x (u x)
    let h := fun x : E4 => direction i a x (u x) + a x (g x)
    MemLp v 2 volume4 ∧ MemLp h 2 volume4 ∧ WeakDirection i v h ∧
      (∀ K : Set E4, Function.support u ⊆ K → Function.support g ⊆ K →
        Function.support v ⊆ K ∧ Function.support h ⊆ K) := by
  intro v h
  have hv : MemLp v 2 volume4 := compact_coefficient_memLp ha haC hu
  have hDa : MemLp (fun x : E4 => direction i a x (u x)) 2 volume4 :=
    compact_coefficient_memLp (direction_smooth i ha) (direction_compact i haC) hu
  have hAg : MemLp (fun x : E4 => a x (g x)) 2 volume4 := compact_coefficient_memLp ha haC hg
  have hh : MemLp h 2 volume4 := hDa.add hAg
  refine ⟨hv, hh, ?_, ?_⟩
  · intro φ hφ hφC
    let ψ := adjointApply a φ
    let p (x : E4) := inner ℂ (φ x) (direction i a x (u x))
    let q (x : E4) := inner ℂ (φ x) (a x (g x))
    let r (x : E4) := inner ℂ (direction i φ x) (v x)
    have hφLp : MemLp φ 2 volume4 := hφ.continuous.memLp_of_hasCompactSupport hφC
    have hDφLp : MemLp (direction i φ) 2 volume4 :=
      (direction_smooth i hφ).continuous.memLp_of_hasCompactSupport (direction_compact i hφC)
    have hp : Integrable p volume4 := inner_integrable hφLp hDa
    have hq : Integrable q volume4 := inner_integrable hφLp hAg
    have hr : Integrable r volume4 := inner_integrable hDφLp hv
    have hTest := (hw ψ (adjoint_apply_smooth ha hφ) (adjoint_apply_compact a hφC)).2.2
    have hLeft (x : E4) : inner ℂ (ψ x) (g x) = q x :=
      (a x).adjoint_inner_left (g x) (φ x)
    have hRight (x : E4) : inner ℂ (direction i ψ x) (u x) = p x + r x := by
      change inner ℂ (direction i (adjointApply a φ) x) (u x) = _
      rw [adjoint_apply_direction i ha hφ, inner_add_left]
      exact congrArg₂ (· + ·) ((direction i a x).adjoint_inner_left (u x) (φ x))
        ((a x).adjoint_inner_left (u x) (direction i φ x))
    have hOld : (∫ x, q x ∂volume4) = -((∫ x, p x ∂volume4) + (∫ x, r x ∂volume4)) := by
      calc
        (∫ x, q x ∂volume4) = ∫ x, inner ℂ (ψ x) (g x) ∂volume4 :=
          (integral_congr_ae (Eventually.of_forall hLeft)).symm
        _ = -(∫ x, inner ℂ (direction i ψ x) (u x) ∂volume4) := hTest
        _ = -(∫ x, (p x + r x) ∂volume4) :=
          congrArg Neg.neg (integral_congr_ae (Eventually.of_forall hRight))
        _ = _ := congrArg Neg.neg (integral_add hp hr)
    refine ⟨inner_integrable hφLp hh, hr, ?_⟩
    calc
      (∫ x, inner ℂ (φ x) (h x) ∂volume4) = ∫ x, (p x + q x) ∂volume4 := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change inner ℂ (φ x) (direction i a x (u x) + a x (g x)) = p x + q x
        exact inner_add_right _ _ _
      _ = (∫ x, p x ∂volume4) + (∫ x, q x ∂volume4) := integral_add hp hq
      _ = -(∫ x, r x ∂volume4) := by rw [hOld]; abel
  · intro K huSupport hgSupport
    constructor
    · intro x hx
      by_contra hxK
      have hZero : u x = 0 := notMem_support.mp (fun h => hxK (huSupport h))
      exact hx (by change a x (u x) = 0; rw [hZero, map_zero])
    · intro x hx
      by_contra hxK
      have hZeroU : u x = 0 := notMem_support.mp (fun h => hxK (huSupport h))
      have hZeroG : g x = 0 := notMem_support.mp (fun h => hxK (hgSupport h))
      exact hx (by
        change direction i a x (u x) + a x (g x) = 0
        rw [hZeroU, hZeroG, map_zero, map_zero, add_zero])

run_cmd recordBoundary "EXACT_ORIGINAL_WEAK_PRODUCT_AND_SUPPORT_READY"

theorem original_weak_direction_representative_support_and_unique :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let F := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
    let dF := fun (A : E4 → F) (i : Fin 4) (x : E4) => fderiv ℝ A x (basis i);
    let WD := fun (i : Fin 4) (u v : E4 → C) =>
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
    (∀ (i : Fin 4) (K : Set E4) (u g : E4 → C),
      IsClosed K → Function.support u ⊆ K →
      MemLp u 2 μ → MemLp g 2 μ → WD i u g →
      ∃ gK : E4 → C, (∀ x : E4, gK x = K.indicator g x) ∧
        gK =ᵐ[μ] g ∧ MemLp gK 2 μ ∧ Function.support gK ⊆ K ∧ WD i u gK) ∧
    (∀ (i : Fin 4) (u g g' : E4 → C),
      MemLp u 2 μ → MemLp g 2 μ → MemLp g' 2 μ →
      WD i u g → WD i u g' → g =ᵐ[μ] g') := by
  intro C F μ d dF WD
  constructor
  · intro i K u g hK hSupport _ hg hw
    exact weak_support i hK hSupport hg hw
  · intro i u g g' _ hg hg' hw hw'
    exact weak_unique i hg hg' hw hw'

theorem original_weak_direction_smooth_coefficient_product :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let F := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
    let dF := fun (A : E4 → F) (i : Fin 4) (x : E4) => fderiv ℝ A x (basis i);
    let WD := fun (i : Fin 4) (u v : E4 → C) =>
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
    ∀ (i : Fin 4) (a : E4 → F) (u g : E4 → C),
      ContDiff ℝ ∞ a → HasCompactSupport a →
      MemLp u 2 μ → MemLp g 2 μ → WD i u g →
      let v := fun x : E4 => a x (u x);
      let h := fun x : E4 => dF a i x (u x) + a x (g x);
      MemLp v 2 μ ∧ MemLp h 2 μ ∧ WD i v h ∧
      (∀ K : Set E4, Function.support u ⊆ K → Function.support g ⊆ K →
        Function.support v ⊆ K ∧ Function.support h ⊆ K) := by
  intro C F μ d dF WD i a u g ha haC hu hg hw
  exact weak_product i a u g ha haC hu hg hw

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
