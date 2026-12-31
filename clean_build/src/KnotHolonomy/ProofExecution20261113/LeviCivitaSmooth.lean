import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus

noncomputable section
open Set Function Filter Bundle Manifold NormedSpace
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "LC_SMOOTH:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.ChartLeviCivita
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
open KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem coordinateField_smoothAt (a : M) (v : Model n) {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) a).source) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (nativeChartCoordinateField (𝓡 n) a v y : TangentBundle (𝓡 n) M)) x := by
  have hv : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞
      (fun y : Model n => (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
        TangentBundle 𝓘(ℝ, Model n) (Model n))) (extChartAt (𝓡 n) a x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hv.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hx))
    (isInvertible_mfderiv_extChartAt hx) (by simp)

run_cmd Lean.logInfo "LC_SMOOTH:COORDINATE_FIELD_NOT_PASS"

theorem chartVector_smoothAt (a : M) (Y : VectorField (n := n) (M := M))
    (U : Set M) (hU : IsOpen U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) U)
    {z : Model n} (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hzu : (extChartAt (𝓡 n) a).symm z ∈ U) :
    ContDiffAt ℝ ∞ (chartVector a Y) z := by
  let e := extChartAt (𝓡 n) a
  let Z := VectorField.mpullback 𝓘(ℝ, Model n) (𝓡 n) e.symm Y
  have hYat := (hY _ hzu).contMDiffAt (hU.mem_nhds hzu)
  have he : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hZsection : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞
      (fun w => (⟨w, Z w⟩ : TangentBundle 𝓘(ℝ, Model n) (Model n))) z := by
    have h := (hYat.contMDiffWithinAt (s := Set.univ)).mpullback_vectorField_preimage he hi (by simp)
    simpa only [Set.preimage_univ, contMDiffWithinAt_univ, Z, e] using h
  have hZ : ContDiffAt ℝ ∞ Z z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mp hZsection
  apply hZ.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  dsimp only [Z, VectorField.mpullback_apply, chartVector]
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hw
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  symm
  apply hinv.inverse_apply_eq.mpr
  symm
  have hc := congrArg (fun f => f (Y (e.symm w)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hw)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  change (mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm w) ((mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (e.symm w)) (Y (e.symm w))) = Y (e.symm w)
  dsimp only [e] at hc ⊢
  convert! hc using 1

run_cmd Lean.logInfo "LC_SMOOTH:CHART_VECTOR_NOT_PASS"
theorem metric_pairing_contMDiffOn (g : SmoothMetric (n := n) M)
    (U : Set M) (hU : IsOpen U)
    (X Y : VectorField (n := n) (M := M))
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun x => g.tensor x (X x) (Y x)) U := by
  intro x hx
  let e := extChartAt (𝓡 n) x
  have hz : e x ∈ e.target := e.map_source (mem_extChartAt_source x)
  have hxu : e.symm (e x) ∈ U := by simpa only [e, extChartAt_to_inv] using hx
  have hcx := chartVector_smoothAt x X U hU hX hz hxu
  have hcy := chartVector_smoothAt x Y U hU hY hz hxu
  have hc : ContDiffAt ℝ ∞ (chartPair g x X Y) (e x) := by
    unfold chartPair
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.sum
    intro j hj
    have hg := (chartMetric_smooth g x i j).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hz)
    have hxi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _ hcx
    have hyj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hcy
    exact (hg.mul hxi).mul hyj
  have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e x :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model n) x)
  have hcomp : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun p => chartPair g x X Y (e p)) x := hc.contMDiffAt.comp x he
  have hlocal : (fun p => chartPair g x X Y (e p)) =ᶠ[nhds x]
      (fun p => g.tensor p (X p) (Y p)) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) x).mem_nhds
      (mem_extChartAt_source x)] with p hp
    rw [chartPair_eq g x X Y (e p) (e.map_source hp), e.left_inv hp]
  exact (hcomp.congr_of_eventuallyEq hlocal.symm).contMDiffWithinAt

run_cmd Lean.logInfo "LC_SMOOTH:METRIC_PAIRING_NOT_PASS"
private theorem inverseGram_smooth (g : SmoothMetric (n := n) M) (a : M)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (chartMetric g a z)⁻¹ i j)
      (extChartAt (𝓡 n) a).target := by
  run_tac do
    let f := Lean.mkPrivateNameCore `KnotHolonomy.ProofExecution20261113.ChartLeviCivita
      `KnotHolonomy.ProofExecution20261113.ChartLeviCivita.chartMetric_inverse_entry_smooth
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent f) $(Lean.mkIdent `g) $(Lean.mkIdent `a) $(Lean.mkIdent `i) $(Lean.mkIdent `j)))

private theorem bracket_smoothOn (U : Set M) (hU : IsOpen U)
    (X Y : VectorField (n := n) (M := M))
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, _root_.VectorField.mlieBracket (𝓡 n) X Y x⟩ :
        TangentBundle (𝓡 n) M)) U := by
  intro x hx
  haveI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  haveI : IsManifold (𝓡 n) ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  exact (((hX x hx).contMDiffAt (hU.mem_nhds hx)).mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
    ((hY x hx).contMDiffAt (hU.mem_nhds hx)) (by simp)).contMDiffWithinAt

run_cmd Lean.logInfo "LC_SMOOTH:GRAM_BRACKET_NOT_PASS"
private theorem lc_pairing_smoothOn (g : SmoothMetric (n := n) M)
    (U : Set M) (hU : IsOpen U)
    (X Y Z : VectorField (n := n) (M := M))
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) U)
    (hZ : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
      (fun x => g.tensor x (leviCivitaFormula g Y X x) (Z x)) U := by
  have d1 := local_mvfderiv_apply_contMDiffOn U hU
    (fun p => g.tensor p (Y p) (Z p)) (metric_pairing_contMDiffOn g U hU Y Z hY hZ) X hX
  have d2 := local_mvfderiv_apply_contMDiffOn U hU
    (fun p => g.tensor p (Z p) (X p)) (metric_pairing_contMDiffOn g U hU Z X hZ hX) Y hY
  have d3 := local_mvfderiv_apply_contMDiffOn U hU
    (fun p => g.tensor p (X p) (Y p)) (metric_pairing_contMDiffOn g U hU X Y hX hY) Z hZ
  have b1 := metric_pairing_contMDiffOn g U hU Y
    (_root_.VectorField.mlieBracket (𝓡 n) X Z) hY (bracket_smoothOn U hU X Z hX hZ)
  have b2 := metric_pairing_contMDiffOn g U hU Z
    (_root_.VectorField.mlieBracket (𝓡 n) Y X) hZ (bracket_smoothOn U hU Y X hY hX)
  have b3 := metric_pairing_contMDiffOn g U hU X
    (_root_.VectorField.mlieBracket (𝓡 n) Z Y) hX (bracket_smoothOn U hU Z Y hZ hY)
  have hr := (((((d1.add d2).sub d3).sub b1).sub b2).add b3).div_const 2
  apply hr.congr
  intro p hp
  exact koszul g p X Y Z
    (((hX p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hZ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))

run_cmd Lean.logInfo "LC_SMOOTH:LC_PAIRING_NOT_PASS"
private theorem inverseGram_reconstruct (g : SmoothMetric (n := n) M) (a : M)
    (V : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    V ((extChartAt (𝓡 n) a).symm z) =
      ∑ i : Fin n, (∑ j : Fin n, (chartMetric g a z)⁻¹ i j *
        g.tensor ((extChartAt (𝓡 n) a).symm z)
          (V ((extChartAt (𝓡 n) a).symm z))
          (nativeChartCoordinateField (𝓡 n) a
            (EuclideanSpace.basisFun (Fin n) ℝ j)
            ((extChartAt (𝓡 n) a).symm z))) • chartFrame a z i := by
  let c : Fin n → ℝ := fun i => (chartVector a V z) i
  let k : Fin n → ℝ := fun j => g.tensor ((extChartAt (𝓡 n) a).symm z)
    (V ((extChartAt (𝓡 n) a).symm z))
    (nativeChartCoordinateField (𝓡 n) a
      (EuclideanSpace.basisFun (Fin n) ℝ j) ((extChartAt (𝓡 n) a).symm z))
  have hk : k = (chartMetric g a z).mulVec c := by
    funext j
    have hf : nativeChartCoordinateField (𝓡 n) a
        (EuclideanSpace.basisFun (Fin n) ℝ j)
        ((extChartAt (𝓡 n) a).symm z) = chartFrame a z j := by
      simpa only [chartFrame] using
        (nativeChartCoordinateField_inverseChart (𝓡 n) a
          (EuclideanSpace.basisFun (Fin n) ℝ j) hz)
    dsimp only [k]
    rw [hf, g.symmetric _ (V ((extChartAt (𝓡 n) a).symm z)) (chartFrame a z j),
      ← chartFrame_reconstruct a V z hz]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, c, chartMetric]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hc : (chartMetric g a z)⁻¹.mulVec k = c := by
    rw [hk, Matrix.mulVec_mulVec, chartMetric_inverse_mul g a z hz, Matrix.one_mulVec]
  conv_lhs => rw [← chartFrame_reconstruct a V z hz]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrFun hc i
  simpa only [Matrix.mulVec, dotProduct, c, k] using h.symm

run_cmd Lean.logInfo "LC_SMOOTH:RECONSTRUCT_NOT_PASS"
theorem leviCivitaFormula_contMDiffOn (g : SmoothMetric (n := n) M)
    (U : Set M) (hU : IsOpen U)
    (X Y : VectorField (n := n) (M := M))
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, leviCivitaFormula g Y X x⟩ : TangentBundle (𝓡 n) M)) U := by
  intro x hx
  let e := extChartAt (𝓡 n) x
  let W : Set M := U ∩ e.source
  have hW : IsOpen W := hU.inter (isOpen_extChartAt_source (I := 𝓡 n) x)
  have hxW : x ∈ W := ⟨hx, mem_extChartAt_source x⟩
  let Z : Fin n → VectorField (n := n) (M := M) := fun j =>
    nativeChartCoordinateField (𝓡 n) x (EuclideanSpace.basisFun (Fin n) ℝ j)
  let V : VectorField (n := n) (M := M) := leviCivitaFormula g Y X
  have hZ (j : Fin n) : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun p => (⟨p, Z j p⟩ : TangentBundle (𝓡 n) M)) W := by
    intro p hp
    exact (coordinateField_smoothAt x _ hp.2).contMDiffWithinAt
  have hpairs (j : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
      (fun p => g.tensor p (V p) (Z j p)) W :=
    lc_pairing_smoothOn g W hW X Y (Z j) (hX.mono inter_subset_left)
      (hY.mono inter_subset_left) (hZ j)
  let coeff : Fin n → M → ℝ := fun i p =>
    ∑ j : Fin n, (chartMetric g x (e p))⁻¹ i j * g.tensor p (V p) (Z j p)
  have hcoeff (i : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (coeff i) W := by
    dsimp only [coeff]
    apply contMDiffOn_finsetSum
    intro j hj
    have hinv : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
        (fun p => (chartMetric g x (e p))⁻¹ i j) W := by
      intro p hp
      have htarget : e p ∈ e.target := e.map_source hp.2
      have hg := (inverseGram_smooth g x i j).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
      have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e p :=
        contMDiffAt_extChartAt' (n := ∞) (by simpa only [e, extChartAt_source] using hp.2)
      exact (hg.contMDiffAt.comp p he).contMDiffWithinAt
    exact hinv.mul (hpairs j)
  have hsum : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun p => (⟨p, ∑ i : Fin n, coeff i p • Z i p⟩ : TangentBundle (𝓡 n) M)) W := by
    apply ContMDiffOn.sum_section
    intro i hi
    exact (hcoeff i).smul_section (hZ i)
  have hsection : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle (𝓡 n) M)) W := by
    apply hsum.congr
    intro p hp
    apply congrArg (fun v => (⟨p, v⟩ : TangentBundle (𝓡 n) M))
    have h := inverseGram_reconstruct g x V (e p) (e.map_source hp.2)
    rw [e.left_inv hp.2] at h
    have hf (i : Fin n) : chartFrame x (e p) i = Z i p := by
      have hz := (nativeChartCoordinateField_inverseChart (𝓡 n) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (e.map_source hp.2)).symm
      change chartFrame x (e p) i = Z i (e.symm (e p)) at hz
      rw [e.left_inv hp.2] at hz
      exact hz
    simp_rw [hf] at h
    simpa only [coeff, Z] using h
  exact ((hsection x hxW).contMDiffAt (hW.mem_nhds hxW)).contMDiffWithinAt

run_cmd Lean.logInfo "LC_SMOOTH:WHOLE_LC_NOT_PASS"
-- Complete source draft awaits actual producer qualification, contract gate and guarded Lean validation.
run_cmd Lean.logInfo "LC_SMOOTH:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth






