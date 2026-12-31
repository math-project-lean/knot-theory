import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore

noncomputable section
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
  (axisCoordinateRegion axisRegion)

def ExpectedWholeB2398 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let E₀ := ℝ × E2
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let Form := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : Form) (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ₀ := fun (s : Circle) (x : E₀) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R₀ := fun (c : CompatibleCover.deckSubgroup n) (x : E₀) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : Form) => ∀ s : Circle,
      ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
        let U : Set E₀ := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
        ∃ α : E₀ → E₀ →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
          (∀ c x, x ∈ U → ∀ v : E₀, α (R₀ c x) (R₀ c v) = α x v) ∧
          ∀ x ∈ U, x.2 ≠ 0 → ∃ hx : Φ₀ s x ∉ range K, ∀ v : E₀,
            let q : P := ⟨Φ₀ s x,hx⟩
            α x v = a q
              ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                (mfderiv 𝓘(ℝ,E₀) (𝓡 3) (Φ₀ s) x
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : Form) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
    let readJet := fun (a : Form) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : Form // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c R
      let O := axisCoordinateRegion K (R / 2) c
      let U := axisRegion K (R / 2) c
      let Φ := fun x : E => tubeMap K (tubeSourceCover n (A.symm x))
      IsOpen O → IsCompact (closure O) → closure O ⊆ W →
      ∃ (S : Set E) (C : ℝ) (value : Core → E → E),
        IsCompact S ∧ S ⊆ W ∧ 0 < C ∧
        (∀ a : Core,
          let flat := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (value a) x (basis ij.1) ij.2) : V)
          ContDiff ℝ ∞ (value a) ∧ support (value a) ⊆ S ∧
          (∀ x ∈ O, (A.symm x).2 ≠ 0 → ∀ hx : Φ x ∉ range K,
            let q : P := ⟨Φ x,hx⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
            ∀ i : Fin 3, value a x i = a.val q (J (basis i))) ∧
          ∃ (hv : MemLp (value a) 2 (volume : Measure E))
            (hf : MemLp flat 2 (volume : Measure E)),
            ‖hv.toLp (value a)‖ + ‖hf.toLp flat‖ ≤
              C * (‖a.property.2.2.1.toLp (readZero a.val)‖ +
                ‖a.property.2.2.2.toLp (readJet a.val)‖)) ∧
        ∀ a b : Core,
          (∫ x in O, ‖value a x - value b x‖ ^ 2 ∂volume) =
            (n : ℝ) * (∫ q in U, ‖readZero a.val q - readZero b.val q‖ ^ 2 ∂μ)

set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
  (the_same_original_axis_plateau_has_its_actual_graph_cutoff)
open OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy
  (the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy)
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open private physicalDerivative physical_read_sq measure_cover_l2 from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
open private smaller_regions smaller_membership integral_indicator_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet
open private outer_row_norm coefficient_fderiv l2_additive_majorant from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate
open private sqrt_l2_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Jet3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ

private def coordinates (α : E3 → E3 →L[ℝ] ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => α x (basis3 i))

private def covectorJet (α : E3 → E3 →L[ℝ] ℝ) (x : E3) : Jet3 :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ α x (basis3 ij.1) (basis3 ij.2))

private def flatJet (v : E3 → E3) (x : E3) : Jet3 :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ v x (basis3 ij.1) ij.2)

private theorem cutoff_coordinate_bounds
    {W S : Set E3} (hW : IsOpen W) (hS : IsCompact S) (hSW : S ⊆ W)
    {χ : E3 → ℝ} {D : ℝ} (hχ : ContDiff ℝ ∞ χ) (hZero : ∀ x ∉ S, χ x = 0)
    (hD : 0 ≤ D) (hSize : ∀ x, |χ x| ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ D)
    {α : E3 → E3 →L[ℝ] ℝ} (hα : ContDiffOn ℝ ∞ α W)
    (hX : MemLp (coordinates α) 2 ((volume : Measure E3).restrict W))
    (hY : MemLp (covectorJet α) 2 ((volume : Measure E3).restrict W)) :
    let v := fun x => χ x • coordinates α x
    ContDiff ℝ ∞ v ∧ support v ⊆ S ∧
      ∃ (hv : MemLp v 2 (volume : Measure E3)) (hf : MemLp (flatJet v) 2 volume),
        ‖hv.toLp v‖ + ‖hf.toLp (flatJet v)‖ ≤
          (1 + D) * ‖hX.toLp (coordinates α)‖ + ‖hY.toLp (covectorJet α)‖ := by
  intro v
  let ν := (volume : Measure E3).restrict W
  let X := coordinates α
  let Y := covectorJet α
  let F := flatJet v
  have hvZero (x : E3) (hx : x ∉ S) : v x = 0 := by
    change χ x • X x = 0
    rw [hZero x hx, zero_smul]
  have hvNear (x : E3) (hx : x ∉ S) : v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hvZero y hy
  have hSupp : support v ⊆ S := support_subset_iff'.mpr hvZero
  have hvSmooth : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · have hXSmooth : ContDiffOn ℝ ∞ X W := by
        apply contDiffOn_piLp'
        intro i
        exact hα.clm_apply contDiffOn_const
      exact ((hχ.contDiffOn.smul hXSmooth) x hx).contDiffAt (hW.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hvNear x (fun hxS => hx (hSW hxS)))
  have hfSmooth : Continuous F := by
    refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi ?_)
    intro ij
    exact (PiLp.continuous_apply 2 _ ij.2).comp
      ((hvSmooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hfZero (x : E3) (hx : x ∉ S) : F x = 0 := by
    have hfd := (hvNear x hx).fderiv_eq (𝕜 := ℝ)
    apply PiLp.ext
    intro ij
    change fderiv ℝ v x (basis3 ij.1) ij.2 = 0
    rw [hfd, fderiv_const_apply, _root_.zero_apply]
    rfl
  have hfSupp : support F ⊆ S := support_subset_iff'.mpr hfZero
  have hv : MemLp v 2 (volume : Measure E3) :=
    hvSmooth.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hS hvZero)
  have hf : MemLp F 2 (volume : Measure E3) :=
    hfSmooth.memLp_of_hasCompactSupport (HasCompactSupport.intro hS hfZero)
  have hvν : MemLp v 2 ν := hv.restrict W
  have hfν : MemLp F 2 ν := hf.restrict W
  have hvEq : ‖hv.toLp v‖ = ‖hvν.toLp v‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_restrict_eq_of_support_subset hv.aestronglyMeasurable (hSupp.trans hSW)]
  have hfEq : ‖hf.toLp F‖ = ‖hfν.toLp F‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable (hfSupp.trans hSW)]
  have hvBound : ‖hvν.toLp v‖ ≤ ‖hX.toLp X‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono hX.eLpNorm_ne_top
    apply eLpNorm_mono hvν.aestronglyMeasurable
    intro x
    change ‖χ x • X x‖ ≤ ‖X x‖
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hSize x).1 (norm_nonneg (X x))
  let err (x : E3) : Jet3 :=
    WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ χ x (basis3 ij.1) * X x ij.2)
  have hfProduct (x : E3) (hx : x ∈ W) : F x = χ x • Y x + err x := by
    apply PiLp.ext
    intro ij
    have hDiffα := ((hα x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hDiffχ := hχ.differentiable (by simp) x
    have hEval := hDiffα.clm_apply (differentiableAt_const (basis3 ij.2))
    let ev : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.2
    have hDerivative := (ev.hasFDerivAt.comp x
      ((hvSmooth.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hCoord : fderiv ℝ (fun y => χ y * α y (basis3 ij.2)) x =
        ev.comp (fderiv ℝ v x) := hDerivative
    change fderiv ℝ v x (basis3 ij.1) ij.2 =
      χ x * fderiv ℝ α x (basis3 ij.1) (basis3 ij.2) +
        fderiv ℝ χ x (basis3 ij.1) * α x (basis3 ij.2)
    rw [← show fderiv ℝ (fun y => χ y * α y (basis3 ij.2)) x (basis3 ij.1) =
      fderiv ℝ v x (basis3 ij.1) ij.2 from DFunLike.congr_fun hCoord _]
    rw [fderiv_fun_mul hDiffχ hEval, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, coefficient_fderiv hDiffα]
    ring
  have hMajor : ∀ᵐ x ∂ν, ‖F x‖ ≤ 1 * ‖Y x‖ + D * ‖X x‖ := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    rw [hfProduct x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hSize x).1 (norm_nonneg _)
    · exact (outer_row_norm (fderiv ℝ χ x) (X x)).trans
        (mul_le_mul_of_nonneg_right (hSize x).2 (norm_nonneg _))
  have hfBound := l2_additive_majorant hY hX hfν (by norm_num : 0 ≤ (1 : ℝ)) hD hMajor
  refine ⟨hvSmooth, hSupp, hv, hf, ?_⟩
  change ‖hv.toLp v‖ + ‖hf.toLp F‖ ≤ _
  rw [hvEq, hfEq]
  exact (add_le_add hvBound hfBound).trans_eq (by ring)

private theorem l2_norm_cover
    {M N F : Type*} [MeasurableSpace M] [MeasurableSpace N] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure M} {ν : Measure N} {f : M → F} {g : N → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) {n : ℝ} (hn : 0 ≤ n)
    (h : (∫ x, ‖f x‖ ^ 2 ∂μ) = n * (∫ y, ‖g y‖ ^ 2 ∂ν)) :
    ‖hf.toLp f‖ = Real.sqrt n * ‖hg.toLp g‖ := by
  rw [← sqrt_l2_integral hf, h, Real.sqrt_mul hn, sqrt_l2_integral hg]

set_option maxHeartbeats 8500000 in
theorem the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates :
    ExpectedWholeB2398 := by
  classical
  intro K n hnPos hn P E V E₀ μ g e D Form T Φ₀ R₀ liftOnAxis readZero readJet Core basis
    c R hR hInner A W O U Φ hO hOC hOW
  let ν := (volume : Measure E).restrict W
  let Q := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisPlateauRegion K R c
  let Up := W ∩ {x : E | (A.symm x).2 ≠ 0}
  have hRt : R ≤ tubeRadius K :=
    hInner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  obtain ⟨hW, _, hCutoffs⟩ := the_same_original_axis_plateau_has_its_actual_graph_cutoff K c R
  obtain ⟨χ, dMax, hχ, hS, _, hSW, hχZero, hχOne, _, _, _, _, hdMax, hχSize⟩ :=
    hCutoffs O hOC hOW
  obtain ⟨_, hOpenUp, hAvoid, _, hGeom, hΦMeas, hOffAxis, hMap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hnPos hn c R hR hInner
  obtain ⟨_, hOinW, hUMeas, hUQ⟩ := smaller_regions K c hR hRt
  have hLifts (a : Core) :
      ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α W ∧
        (∀ x ∈ Up, ∃ hp : Φ x ∉ range K, ∀ u : E,
          α x u = a.val ⟨Φ x,hp⟩ (physicalDerivative K n c x hp u)) ∧
        MemLp (coordinates α) 2 ν ∧ MemLp (covectorJet α) 2 ν ∧
        (∫ x, ‖coordinates α x‖ ^ 2 ∂ν) = (n : ℝ) * ∫ q in Q, ‖readZero a.val q‖ ^ 2 ∂μ ∧
        (∫ x, ‖covectorJet α x‖ ^ 2 ∂ν) = (n : ℝ) * ∫ q in Q, ‖readJet a.val q‖ ^ 2 ∂μ := by
    obtain ⟨α, hα, hNative, hX, hY, hXI, hYI, _⟩ :=
      the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy K n hnPos hn a.val
        a.property.1 a.property.2.1 a.property.2.2.1 a.property.2.2.2 c R hR hInner
    refine ⟨α, hα, ?_, hX, hY, hXI, hYI⟩
    intro x hx
    obtain ⟨hp, hEval, _⟩ := hNative x hx
    exact ⟨hp, hEval⟩
  choose α hα hNative hX hY hXI hYI using hLifts
  let value (a : Core) (x : E) : E := χ x • coordinates (α a) x
  have hValue (a : Core) (x : E) (hx : x ∈ O) (hz : (A.symm x).2 ≠ 0)
      (hp : Φ x ∉ range K) (i : Fin 3) :
      value a x i = a.val ⟨Φ x,hp⟩ (physicalDerivative K n c x hp (basis i)) := by
    obtain ⟨hx', hEval⟩ := hNative a x ⟨hOinW hx,hz⟩
    change χ x * α a x (basis i) = _
    rw [hχOne x hx, one_mul]
    exact hEval (basis i)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  let C := Real.sqrt (n : ℝ) * (1 + dMax)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.2 hnReal) (by linarith)
  refine ⟨tsupport χ, C, value, hS, hSW, hC, ?_, ?_⟩
  · intro a flat
    obtain ⟨hSmooth, hSupport, hv, hf, hBound⟩ :=
      cutoff_coordinate_bounds hW hS hSW hχ hχZero hdMax hχSize (hα a) (hX a) (hY a)
    refine ⟨hSmooth, hSupport, hValue a, hv, hf, ?_⟩
    let h0 := a.property.2.2.1
    let h1 := a.property.2.2.2
    have hNormX := l2_norm_cover (hX a) (h0.restrict Q) hnReal.le (hXI a)
    have hNormY := l2_norm_cover (hY a) (h1.restrict Q) hnReal.le (hYI a)
    have hRest0 : ‖(h0.restrict Q).toLp (readZero a.val)‖ ≤ ‖h0.toLp (readZero a.val)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono h0.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hRest1 : ‖(h1.restrict Q).toLp (readJet a.val)‖ ≤ ‖h1.toLp (readJet a.val)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono h1.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    change ‖hv.toLp (value a)‖ + ‖hf.toLp flat‖ ≤
      C * (‖h0.toLp (readZero a.val)‖ + ‖h1.toLp (readJet a.val)‖)
    refine hBound.trans ?_
    rw [hNormX, hNormY]
    calc
      _ ≤ (1 + dMax) * (Real.sqrt (n : ℝ) * ‖h0.toLp (readZero a.val)‖) +
          Real.sqrt (n : ℝ) * ‖h1.toLp (readJet a.val)‖ := by
        gcongr
      _ ≤ C * (‖h0.toLp (readZero a.val)‖ + ‖h1.toLp (readJet a.val)‖) := by
        dsimp only [C]
        nlinarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hdMax)
          (norm_nonneg (h1.toLp (readJet a.val)))]
  · intro a b
    obtain ⟨_, hAdd, hScale, _⟩ :=
      the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnPos hn
    obtain ⟨bNeg, hNeg, _⟩ := hScale (-1) b
    obtain ⟨ab, hAB, _⟩ := hAdd a bNeg
    have hSub : ab.val = a.val + (-1 : ℝ) • b.val := hAB.trans (congrArg (a.val + ·) hNeg)
    let F (x : E) := value a x - value b x
    let G (q : P) := readZero a.val q - readZero b.val q
    have hG : MemLp G 2 μ := a.property.2.2.1.sub b.property.2.2.1
    have hFa : Continuous (value a) :=
      (cutoff_coordinate_bounds hW hS hSW hχ hχZero hdMax hχSize (hα a) (hX a) (hY a)).1.continuous
    have hFb : Continuous (value b) :=
      (cutoff_coordinate_bounds hW hS hSW hχ hχZero hdMax hχSize (hα b) (hX b) (hY b)).1.continuous
    have hF : AEStronglyMeasurable F ν := (hFa.sub hFb).aestronglyMeasurable
    have hUae : ∀ᵐ x ∂ν, x ∈ Up := by
      change ∀ᵐ x ∂((volume : Measure E).restrict W), x ∈ Up
      rw [hOffAxis]
      exact ae_restrict_mem hOpenUp.measurableSet
    have hPoint (x : E) (hx : x ∈ Up) (hxO : x ∈ O) (hp : Φ x ∉ range K) :
        ‖F x‖ = ‖G ⟨Φ x,hp⟩‖ := by
      let q : P := ⟨Φ x,hp⟩
      let J := physicalDerivative K n c x hp
      have hLeft : F x = WithLp.toLp 2 (fun i : Fin 3 => ab.val q (J (basis i))) := by
        apply PiLp.ext
        intro i
        change value a x i - value b x i = ab.val q (J (basis i))
        rw [hValue a x hxO hx.2 hp i, hValue b x hxO hx.2 hp i, hSub]
        change a.val q (J (basis i)) - b.val q (J (basis i)) =
          (a.val q + (-1 : ℝ) • b.val q) (J (basis i))
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      have hRight : G q = readZero ab.val q := by
        apply PiLp.ext
        intro i
        change a.val q (e q i) - b.val q (e q i) = ab.val q (e q i)
        rw [hSub]
        change a.val q (e q i) - b.val q (e q i) = (a.val q + (-1 : ℝ) • b.val q) (e q i)
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      change ‖F x‖ = ‖G q‖
      rw [hLeft, hRight]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (physical_read_sq K n hn ab.val ab.property.1 q J (hGeom x hx hp).1 (hGeom x hx hp).2).1
    have hIndNorm : ∀ᵐ x ∂ν, ∃ hp : Φ x ∉ range K,
        ‖O.indicator F x‖ = ‖U.indicator G ⟨Φ x,hp⟩‖ := by
      filter_upwards [hUae] with x hx
      let hp := hAvoid x hx
      refine ⟨hp, ?_⟩
      have hMem : x ∈ O ↔ (⟨Φ x,hp⟩ : P) ∈ U := smaller_membership K n c hR hRt x hx.1 hp
      by_cases hXO : x ∈ O
      · simp only [indicator_of_mem hXO, indicator_of_mem (hMem.mp hXO)]
        exact hPoint x hx hXO hp
      · simp only [indicator_of_notMem hXO, indicator_of_notMem (mt hMem.mpr hXO), norm_zero]
    obtain ⟨_, hIndInt⟩ := measure_cover_l2 n Φ ν μ Q hΦMeas hMap
      (O.indicator F) (U.indicator G) (hF.indicator hO.measurableSet)
      (hG.indicator hUMeas) hIndNorm
    have hLeft : ν.restrict O = (volume : Measure E).restrict O :=
      Measure.restrict_restrict_of_subset hOinW
    rw [integral_indicator_norm_sq F hO.measurableSet ν,
      integral_indicator_norm_sq G hUMeas (μ.restrict Q), hLeft,
      Measure.restrict_restrict_of_subset hUQ] at hIndInt
    exact hIndInt

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
