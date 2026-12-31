import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests

universe u

def ExpectedWholeB2294 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let smooth := fun (β : F) => CovariantSobolev.SmoothTensor ℝ
    (fun q => (β q).toContinuousMultilinearMap);
  let star := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let project := fun (β : F) (q : P) => (1 / 2 : ℝ) • (β q + star β q);
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let read := fun (β : F) (q : P) (i : Fin 6) => β q
    ![e q (ASDGeometry.pairFirst i),e q (ASDGeometry.pairSecond i)];
  ∀ (β : F), smooth β →
    smooth (star β) ∧ smooth (project β) ∧
    (∀ q : P, star (project β) q = project β q) ∧
    (∀ q : P, β q = 0 → project β q = 0) ∧
    (∀ q : P, star β q = β q → project β q = β q) ∧
    ∀ (q : P) (i : Fin 6), read (project β) q i =
      (read β q i + ε q * read β q (ASDGeometry.complementaryPair i)) / 2


set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofExecution20261113 CovariantSobolev
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness (original_smooth_iff_chart)
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
  (original_native_hodge_twice)
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

open private axis open_immersion_has_invertible_differential
  actual_chart_orientation_coefficient_regular locally_regular_orientation_has_smooth_sign
  physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero
  hodge_in_physical_axes physical_hodge_coeff_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

open private alternating_pair_expansion pairSign
  from KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

open private nativeHodgeLinear native_hodge_on_metricFrame wedgeCoeff unitVec
  from KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private pair_unit_wedge
  from KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation

set_option linter.style.haveILetI false

private theorem physical_scalar_hodge_smooth
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ASDGeometry.TwoForm G),
      SmoothTensor ℝ (fun q => (F q).toContinuousMultilinearMap) →
      SmoothTensor ℝ (fun q => (ASDGeometry.hodgeAt G g q (F q)).toContinuousMultilinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F hF
  apply (original_smooth_iff_chart ℝ _).2
  intro a β
  let P := ASDGeometry.Complement G
  let I := 𝓘(ℝ, Model 4)
  let c := extChartAt (𝓡 4) a
  let φ := c.symm
  let incl : P → Completion.Ambient d := Subtype.val
  let f := incl ∘ φ
  let A := chartMetric g a
  let sign (x : Model 4) : ℝ :=
    if 0 < G.ambientOrientation.topForm (f x) (fun i => mfderiv I (𝓡 4) f x (axis i)) then 1 else -1
  have hc : ContMDiffOn I (𝓡 4) ∞ φ c.target := contMDiffOn_extChartAt_symm a
  have hct : IsOpen c.target := isOpen_extChartAt_target a
  have hi (x : Model 4) (hx : x ∈ c.target) : (mfderiv I (𝓡 4) φ x).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hx
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
  have hInc (q : P) : (mfderiv (𝓡 4) (𝓡 4) incl q).IsInvertible := by
    have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ incl q :=
      IsImmersionAtOfComplement.of_opens G.complementOpen q
    exact open_immersion_has_invertible_differential incl
      G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q hImm.isImmersionAt
  have hIn : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  have hf : ContMDiffOn I (𝓡 4) ∞ f c.target := hIn.comp_contMDiffOn hc
  have hDiff (x : Model 4) (hx : x ∈ c.target) :
      mfderiv I (𝓡 4) f x = (mfderiv (𝓡 4) (𝓡 4) incl (φ x)).comp (mfderiv I (𝓡 4) φ x) :=
    mfderiv_comp x (hIn.contMDiffAt.mdifferentiableAt (by simp))
      (((hc x hx).contMDiffAt (hct.mem_nhds hx)).mdifferentiableAt (by simp))
  have hSig : ContDiffOn ℝ ∞ sign c.target :=
    locally_regular_orientation_has_smooth_sign _
      (actual_chart_orientation_coefficient_regular G.ambientOrientation f c.target hct hf
        (fun x hx => by rw [hDiff x hx]; exact (hInc (φ x)).comp (hi x hx)))
  have hA : ContDiffOn ℝ ∞ A c.target := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact g.coefficients_smooth a i j
  let FinPair (l : Fin 6) : Fin 2 → Fin 4 := ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l]
  let read (γ : Fin 2 → Fin 4) (x : Model 4) :=
    F (φ x) (fun j => chartFrame a x (γ j))
  let H (l : Fin 6) (x : Model 4) := sign x •
    ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A x) l k •
      read (FinPair k) x
  have hH (l : Fin 6) : ContDiffOn ℝ ∞ (H l) c.target := by
    apply hSig.smul
    apply ContDiffOn.sum
    intro k _
    exact (physical_hodge_coeff_smooth hA
      (fun x hx => ChartLeviCivita.chartMetric_posDef g a x hx) l k).smul
      ((original_smooth_iff_chart ℝ _).1 hF a (FinPair k))
  have hRead (x : Model 4) (hx : x ∈ c.target) (l : Fin 6) :
      ASDGeometry.hodgeAt G g (φ x) (F (φ x))
        ![chartFrame a x (ASDGeometry.pairFirst l), chartFrame a x (ASDGeometry.pairSecond l)] =
      H l x := by
    obtain ⟨Eₓ, hEₓ⟩ := hi x hx
    have hChart (i : Fin 4) : chartFrame a x i = Eₓ (axis i) := by
      calc
        _ = mfderiv I (𝓡 4) φ x (axis i) := by
          simp only [chartFrame, φ, c, axis, EuclideanSpace.basisFun_apply]
          rfl
        _ = Eₓ (axis i) := (DFunLike.congr_fun hEₓ _).symm
    have hAG : (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) = A x := by
      ext i j
      rw [← hChart, ← hChart]
      rfl
    have hSignEq : sign x =
        if 0 < ASDGeometry.orientationForm G (φ x) (fun i => Eₓ (axis i)) then 1 else -1 := by
      have hVec (i : Fin 4) : mfderiv I (𝓡 4) f x (axis i) =
          mfderiv (𝓡 4) (𝓡 4) incl (φ x) (Eₓ (axis i)) := by
        rw [hDiff x hx]
        change mfderiv (𝓡 4) (𝓡 4) incl (φ x) (mfderiv I (𝓡 4) φ x (axis i)) = _
        exact congrArg (fun y : Model 4 => mfderiv (𝓡 4) (𝓡 4) incl (φ x) y)
          (DFunLike.congr_fun hEₓ _).symm
      simp only [sign, hVec]
      rfl
    have hAP : Matrix.PosDef (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) := by
      rw [hAG]
      exact ChartLeviCivita.chartMetric_posDef g a x hx
    have hv := physical_volume_coefficient_in_actual_axes G g (φ x) Eₓ hAP
      (native_ambient_inclusion_orientation_ne_zero G (φ x))
    have hv' : ASDGeometry.volumeCoefficient G g (φ x) *
        Matrix.det (fun i j => (ASDGeometry.tangentCoordinates G (φ x) (Eₓ (axis j))).ofLp i) =
        sign x * Real.sqrt (Matrix.det (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j)))) := by
      rw [hSignEq]
      exact hv
    have hExact := hodge_in_physical_axes G g (φ x) Eₓ (F (φ x)) hAP (sign x) hv' l
    change ASDGeometry.hodgeAt G g (φ x) (F (φ x))
        ![Eₓ (axis (ASDGeometry.pairFirst l)), Eₓ (axis (ASDGeometry.pairSecond l))] =
      sign x • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) l k •
          F (φ x) ![Eₓ (axis (ASDGeometry.pairFirst k)), Eₓ (axis (ASDGeometry.pairSecond k))] at hExact
    rw [hAG] at hExact
    rw [hChart, hChart, hExact]
    apply congrArg (fun t : ℝ => sign x • t)
    apply Finset.sum_congr rfl
    intro k _
    rw [← hChart, ← hChart]
    have hPair : (fun j => chartFrame a x (FinPair k j)) =
        ![chartFrame a x (ASDGeometry.pairFirst k), chartFrame a x (ASDGeometry.pairSecond k)] := by
      funext j
      fin_cases j <;> rfl
    simp only [read, hPair]
  have hSum : ContDiffOn ℝ ∞ (fun x =>
      ∑ l : Fin 6, pairSign (β 0) (β 1) l • H l x) c.target :=
    ContDiffOn.sum (fun l _ => (hH l).const_smul (pairSign (β 0) (β 1) l))
  apply hSum.congr
  intro x hx
  change ASDGeometry.hodgeAt G g (φ x) (F (φ x)) (fun j => chartFrame a x (β j)) = _
  have hβ : (fun j => chartFrame a x (β j)) = ![chartFrame a x (β 0), chartFrame a x (β 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hβ, alternating_pair_expansion (ASDGeometry.hodgeAt G g (φ x) (F (φ x))) (chartFrame a x)]
  exact Finset.sum_congr rfl (fun l _ => congrArg (fun t : ℝ => pairSign (β 0) (β 1) l • t) (hRead x hx l))

/-- The literal physical Hodge and its scalar self-dual projection preserve the
same regular tests and have the original six signed readouts. -/
theorem the_same_original_scalar_physical_hodge_preserves_the_same_regular_smooth_tests :
    ExpectedWholeB2294.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g F smooth star project ε e read β hβ
  have hs : smooth (star β) := physical_scalar_hodge_smooth G g β hβ
  have hp : smooth (project β) := by
    apply (original_smooth_iff_chart ℝ _).2
    intro a i
    have hform := (original_smooth_iff_chart ℝ _).1 hβ a i
    have hstar := (original_smooth_iff_chart ℝ _).1 hs a i
    refine ((hform.add hstar).const_smul (1 / 2 : ℝ)).congr ?_
    intro x _
    rfl
  refine ⟨hs, hp, ?_, ?_, ?_, ?_⟩
  · intro q
    let H := nativeHodgeLinear G g q ℝ
    have hh : H (H (β q)) = β q := original_native_hodge_twice S q ℝ (β q)
    change H ((1 / 2 : ℝ) • (β q + H (β q))) = (1 / 2 : ℝ) • (β q + H (β q))
    rw [map_smul, map_add, hh, add_comm (H (β q))]
  · intro q hz
    let H := nativeHodgeLinear G g q ℝ
    change (1 / 2 : ℝ) • (β q + H (β q)) = 0
    rw [hz, map_zero, add_zero, smul_zero]
  · intro q hStar
    change (1 / 2 : ℝ) • (β q + star β q) = β q
    rw [hStar, ← two_smul ℝ (β q), smul_smul]
    norm_num
  · intro q i
    have h := native_hodge_on_metricFrame G g q (β q)
      (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)
    change read (star β) q i = ε q •
      (∑ k : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst i))
        (unitVec (ASDGeometry.pairSecond i)) k •
          read β q (ASDGeometry.complementaryPair k)) at h
    have hRead : read (star β) q i = ε q • read β q (ASDGeometry.complementaryPair i) := by
      simpa only [pair_unit_wedge, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] using h
    change (1 / 2 : ℝ) * (read β q i + read (star β) q i) = _
    rw [hRead, smul_eq_mul]
    ring


end KnotHolonomy.ProofExecution20261113.OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests
