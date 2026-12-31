import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy

def ExpectedWholeB2372 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let JSpace := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let ASource := ℝ × E2
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let U₀ := fun r : ℝ => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ₀ := fun (s : Circle) (x : ASource) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R₀ := fun (c : CompatibleCover.deckSubgroup n) (x : ASource) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    ∀ a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
      let T := fun q : P => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let read0 := fun q : P => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
      let read1 := fun q : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D T 1 q ![e q ij.1,e q ij.2]) : JSpace)
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
        ∃ β : ASource → ASource →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (U₀ r) ∧
        (∀ c x, x ∈ U₀ r → ∀ v : ASource, β (R₀ c x) (R₀ c v) = β x v) ∧
        ∀ x ∈ U₀ r, x.2 ≠ 0 → ∃ hx : Φ₀ s x ∉ range K, ∀ v : ASource,
          let q : P := ⟨Φ₀ s x,hx⟩
          β x v = a q ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
            (mfderiv 𝓘(ℝ,ASource) (𝓡 3) (Φ₀ s) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
      MemLp read0 2 μ → MemLp read1 2 μ →
      ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R
        let V := complementTubeBall K R ∩ {q : P | (tubeInverse K q).1 ∈ tubeLongitudeArc c}
        let Φ : E → S3 := fun x => tubeMap K (tubeSourceCover n (A.symm x))
        let U := W ∩ {x : E | (A.symm x).2 ≠ 0}
        ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α W ∧
          (∀ x ∈ U, ∃ hx : Φ x ∉ range K,
            let q : P := ⟨Φ x,hx⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
            (∀ u : E, α x u = a q (J u)) ∧
            ∀ i j : Fin 3, fderiv ℝ α x (b i) (b j) =
              CovariantSobolev.jetAt ℝ g D T 1 q ![J (b i),J (b j)]) ∧
          let ν := (volume : Measure E).restrict W
          let X := fun x : E => (WithLp.toLp 2 (fun i => α x (b i)) : E)
          let Y := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ α x (b ij.1) (b ij.2)) : JSpace)
          MemLp X 2 ν ∧ MemLp Y 2 ν ∧
          (∫ x, ‖X x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read0 q‖ ^ 2 ∂μ) ∧
          (∫ x, ‖Y x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read1 q‖ ^ 2 ∂μ) ∧
          let Z := WithLp 2 (E × ℝ)
          let rows := fun v : JSpace =>
            (WithLp.toLp 2
              ((WithLp.toLp 2 (![v (1,2)-v (2,1),v (2,0)-v (0,2),v (0,1)-v (1,0)] :
                Fin 3 → ℝ) : E), -(∑ i : Fin 3, v (i,i))) : Z)
          let pointRows := fun x => rows (Y x)
          let physicalRows := fun q => rows (read1 q)
          MemLp pointRows 2 ν ∧ MemLp physicalRows 2 (μ.restrict V) ∧
          (∀ x ∈ U, ∀ hx : Φ x ∉ range K,
            ‖pointRows x‖ = ‖physicalRows ⟨Φ x,hx⟩‖) ∧
          (∫ x, ‖pointRows x‖ ^ 2 ∂ν) =
            (n : ℝ) * (∫ q in V, ‖physicalRows q‖ ^ 2 ∂μ) ∧
          ∀ (χ : E → ℝ) (C : Set E) (aMax dMax : ℝ),
            ContDiff ℝ ∞ χ → IsCompact C → C ⊆ W → (∀ x ∉ C, χ x = 0) →
            0 ≤ aMax → 0 ≤ dMax →
            (∀ x ∈ W, |χ x| ≤ aMax ∧ ‖fderiv ℝ χ x‖ ≤ dMax) →
            ∀ (O : Set E), IsOpen O → O ⊆ W → (∀ x ∈ O, χ x = 1) →
              Real.sqrt (∫ x in O, ‖Y x‖ ^ 2 ∂volume) ≤
                aMax * Real.sqrt ((n : ℝ) * (∫ q in V, ‖physicalRows q‖ ^ 2 ∂μ)) +
                  4 * dMax * Real.sqrt ((n : ℝ) * (∫ q in V, ‖read0 q‖ ^ 2 ∂μ))

set_option backward.isDefEq.respectTransparency false

open CovariantSobolev
open FirstCovariantTensor (firstTensor firstTensor_full_value)
open OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
  (the_same_original_end_scalar_core_keeps_its_actual_axis_arclength_jets)
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate
  (the_same_original_end_axis_arclength_cutoff_has_its_actual_flat_graph_estimate)
open private physicalDerivative covector_sum_sq measure_cover_l2 from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
open private spatialRows spatialRows_apply spatialRows_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate
open private toLp_sq_norm_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Jet3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Rows3 := WithLp 2 (E3 × ℝ)
private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev Form3 (K : Representative) := (p : P3 K) → TangentSpace (𝓡 3) p →L[ℝ] ℝ
private abbrev formTensor {K : Representative} (a : Form3 K) :
    Tensor (n := 3) (V := Bundle.Trivial (P3 K) ℝ) 1 :=
  fun p => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)

private theorem rows_squared (v : Jet3) :
    ‖spatialRows v‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (v (i,j) - v (j,i)) ^ 2) +
        (∑ i : Fin 3, v (i,i)) ^ 2 := by
  rw [spatialRows_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  change (v (1,2) - v (2,1)) ^ 2 + (v (2,0) - v (0,2)) ^ 2 + (v (0,1) - v (1,0)) ^ 2 +
      (-(v (0,0) + v (1,1) + v (2,2))) ^ 2 = _
  ring

private theorem sum_sq_basis_change (F : E3 → E3 → ℝ)
    (hLeft : ∀ w, ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = F v w)
    (hRight : ∀ v, ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = F v w)
    (b d : OrthonormalBasis (Fin 3) ℝ E3) :
    (∑ i : Fin 3, ∑ j : Fin 3, F (b i) (b j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, F (d i) (d j) ^ 2 := by
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, F (b i) (d j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨ℓ, hℓ⟩ := hRight (b i)
      simpa only [hℓ] using covector_sum_sq ℓ b d
    _ = ∑ j : Fin 3, ∑ i : Fin 3, F (b i) (d j) ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin 3, ∑ i : Fin 3, F (d i) (d j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨ℓ, hℓ⟩ := hLeft (d j)
      simpa only [hℓ] using covector_sum_sq ℓ b d
    _ = _ := Finset.sum_comm

private theorem trace_by_inner_shift (F : E3 → E3 → ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    (∑ i : Fin 3, ∑ j : Fin 3, (F (b i) (b j) + ⟪b i,b j⟫_ℝ) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, F (b i) (b j) ^ 2) + 2 * (∑ i : Fin 3, F (b i) (b i)) + 3 := by
  classical
  have hEntry (i j : Fin 3) : (F (b i) (b j) + ⟪b i,b j⟫_ℝ) ^ 2 =
      F (b i) (b j) ^ 2 + if i = j then 2 * F (b i) (b j) + 1 else 0 := by
    rw [b.inner_eq_ite]
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> ring
  have hDiagonal (i : Fin 3) :
      (∑ j : Fin 3, if i = j then 2 * F (b i) (b j) + 1 else 0) = 2 * F (b i) (b i) + 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  calc
    _ = (∑ i : Fin 3, ∑ j : Fin 3, F (b i) (b j) ^ 2) +
        ∑ i : Fin 3, (2 * F (b i) (b i) + 1) := by
      simp only [hEntry, Finset.sum_add_distrib, hDiagonal]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

private theorem orthonormal_row_norm (F : E3 → E3 → ℝ)
    (hLeft : ∀ w, ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = F v w)
    (hRight : ∀ v, ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = F v w)
    (b d : OrthonormalBasis (Fin 3) ℝ E3) :
    ‖spatialRows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => F (b ij.1) (b ij.2)))‖ =
      ‖spatialRows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => F (d ij.1) (d ij.2)))‖ := by
  have hSq := sum_sq_basis_change F hLeft hRight b d
  let shifted (v w : E3) := F v w + ⟪v,w⟫_ℝ
  have hShiftLeft (w : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = shifted v w := by
    obtain ⟨ℓ, hℓ⟩ := hLeft w
    refine ⟨ℓ + InnerProductSpace.toDual ℝ E3 w, ?_⟩
    intro v
    simp only [_root_.add_apply, hℓ, InnerProductSpace.toDual_apply_apply, shifted]
    rw [real_inner_comm w v]
  have hShiftRight (v : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = shifted v w := by
    obtain ⟨ℓ, hℓ⟩ := hRight v
    refine ⟨ℓ + InnerProductSpace.toDual ℝ E3 v, ?_⟩
    intro w
    simp only [_root_.add_apply, hℓ, InnerProductSpace.toDual_apply_apply, shifted]
  have hShift := sum_sq_basis_change shifted hShiftLeft hShiftRight b d
  change (∑ i : Fin 3, ∑ j : Fin 3, (F (b i) (b j) + ⟪b i,b j⟫_ℝ) ^ 2) =
    ∑ i : Fin 3, ∑ j : Fin 3, (F (d i) (d j) + ⟪d i,d j⟫_ℝ) ^ 2 at hShift
  rw [trace_by_inner_shift, trace_by_inner_shift] at hShift
  have hTrace : (∑ i : Fin 3, F (b i) (b i)) = ∑ i : Fin 3, F (d i) (d i) := by
    linarith only [hSq, hShift]
  let skew (v w : E3) := F v w - F w v
  have hSkewLeft (w : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = skew v w := by
    obtain ⟨l, hl⟩ := hLeft w
    obtain ⟨r, hr⟩ := hRight w
    exact ⟨l - r, fun v => by simp only [_root_.sub_apply, hl, hr, skew]⟩
  have hSkewRight (v : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = skew v w := by
    obtain ⟨l, hl⟩ := hLeft v
    obtain ⟨r, hr⟩ := hRight v
    exact ⟨r - l, fun w => by simp only [_root_.sub_apply, hl, hr, skew]⟩
  have hSkew := sum_sq_basis_change skew hSkewLeft hSkewRight b d
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rows_squared, rows_squared]
  change (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, skew (b i) (b j) ^ 2) +
      (∑ i : Fin 3, F (b i) (b i)) ^ 2 =
    (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, skew (d i) (d j) ^ 2) +
      (∑ i : Fin 3, F (d i) (d i)) ^ 2
  rw [hSkew, hTrace]

private theorem actual_physical_row_norm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Form3 K) (hT : SmoothTensor ℝ (formTensor a)) (p : P3 K) (J : E3 →L[ℝ] TangentSpace (𝓡 3) p)
    (hJ : Function.Bijective J)
    (hInner : ∀ u v : E3, (BoundaryConeMetric.metric K (n : ℝ) hn).tensor p (J u) (J v) = ⟪u,v⟫_ℝ) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P3 K) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1 p
    ‖spatialRows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g D (formTensor a) 1 p ![J (basis3 ij.1),J (basis3 ij.2)]))‖ =
      ‖spatialRows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        jetAt ℝ g D (formTensor a) 1 p ![e ij.1,e ij.2]))‖ := by
  intro g D e
  let L := LinearEquiv.ofBijective J.toLinearMap hJ
  let v (i : Fin 3) : E3 := L.symm (e i)
  have hVe (i : Fin 3) : J (v i) = e i := L.apply_symm_apply _
  have hOrtho : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [← hInner, hVe i, hVe j]
    exact patchedConeFrame_inner K hn 1 p i j
  have hSpan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    have hReconstruct : (∑ i : Fin 3,
        patchedConeCoframe K (n : ℝ) 1 p i (J w) • v i) = w := by
      have h := congrArg L.symm (patchedConeFrame_expansion K hn 1 p (J w))
      simp only [map_sum, map_smul] at h
      exact h.trans (L.symm_apply_apply w)
    rw [← hReconstruct]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  let d := OrthonormalBasis.mk hOrtho hSpan
  have hd (i : Fin 3) : J (d i) = e i := by
    change J ((OrthonormalBasis.mk hOrtho hSpan) i) = e i
    rw [OrthonormalBasis.coe_mk hOrtho hSpan]
    exact hVe i
  let T := firstTensor ℝ g D (formTensor a) hT p
  let F (u v : E3) := T ![J u,J v]
  have hRead (args : Fin 2 → TangentSpace (𝓡 3) p) :
      T args = jetAt ℝ g D (formTensor a) 1 p args :=
    congrFun (firstTensor_full_value ℝ g D (formTensor a) hT p) args
  have hLeft (w : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = F v w := by
    refine ⟨(T.toContinuousLinearMap ![0,J w] 0).comp J, ?_⟩
    intro v
    change T (Function.update ![0,J w] 0 (J v)) = T ![J v,J w]
    congr 1
    funext k
    fin_cases k <;> simp
  have hRight (v : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = F v w := by
    refine ⟨(T.toContinuousLinearMap ![J v,0] 1).comp J, ?_⟩
    intro w
    change T (Function.update ![J v,0] 1 (J w)) = T ![J v,J w]
    congr 1
    funext k
    fin_cases k <;> simp
  simpa only [F, hRead, hd] using orthonormal_row_norm F hLeft hRight basis3 d

private theorem row_readout_memLp {X : Type*} [MeasurableSpace X] {m : Measure X}
    {v : X → Jet3} (hv : MemLp v 2 m) : MemLp (spatialRows ∘ v) 2 m :=
  MemLp.of_le_mul hv (spatialRows.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => spatialRows_norm_le (v x))

private theorem sqrt_l2_integral {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {m : Measure X} {f : X → Z} (hf : MemLp f 2 m) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂m) = ‖hf.toLp f‖ := by
  rw [← toLp_sq_norm_integral hf, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 7500000 in
theorem the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy :
    ExpectedWholeB2372 := by
  intro K n hn hn' P E JSpace ASource μ g D e b U₀ Φ₀ R₀ a T read0 read1 hT hLocal h0 h1
    c R hR hRInner A W V Φ U
  obtain ⟨α, hSmooth, hNative, hX, hY, hXInt, hYInt⟩ :=
    the_same_original_end_scalar_core_keeps_its_actual_axis_arclength_jets K n hn hn' a hT hLocal h0 h1
      c R hR hRInner
  obtain ⟨_, hOpenU, hAvoid, _, hGeom, hΦmeas, hOffAxis, hMap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hn hn' c R hR hRInner
  refine ⟨α, hSmooth, hNative, hX, hY, hXInt, hYInt, ?_⟩
  intro rowMap pointRows physicalRows
  let ν := (volume : Measure E).restrict W
  let X (x : E) : E := WithLp.toLp 2 (fun i => α x (b i))
  let Y (x : E) : JSpace := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ α x (b ij.1) (b ij.2))
  have hRows (v : JSpace) : rowMap v = spatialRows v := (spatialRows_apply v).symm
  have hPointEq : pointRows = spatialRows ∘ Y := funext fun x => hRows (Y x)
  have hPhysicalEq : physicalRows = spatialRows ∘ read1 := funext fun q => hRows (read1 q)
  have hPhys : MemLp physicalRows 2 μ := by
    rw [hPhysicalEq]
    exact row_readout_memLp h1
  have hPointMeas : AEStronglyMeasurable pointRows ν := by
    rw [hPointEq]
    exact spatialRows.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hRowNorm (x : E) (hx : x ∈ U) (hp : Φ x ∉ range K) :
      ‖pointRows x‖ = ‖physicalRows ⟨Φ x,hp⟩‖ := by
    let q : P := ⟨Φ x,hp⟩
    let J := physicalDerivative K n c x hp
    obtain ⟨_, _, hCov⟩ := hNative x hx
    have hYRead : Y x = WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        jetAt ℝ g D T 1 q ![J (b ij.1),J (b ij.2)]) :=
      congrArg (WithLp.toLp 2) (funext fun ij => hCov ij.1 ij.2)
    change ‖rowMap (Y x)‖ = ‖rowMap (read1 q)‖
    rw [hRows (Y x), hRows (read1 q), hYRead]
    exact actual_physical_row_norm K n hn' a hT q J (hGeom x hx hp).1 (hGeom x hx hp).2
  have hUae : ∀ᵐ x ∂ν, x ∈ U := by
    change ∀ᵐ x ∂((volume : Measure E).restrict W), x ∈ U
    rw [hOffAxis]
    exact ae_restrict_mem hOpenU.measurableSet
  have hNormAe : ∀ᵐ x ∂ν, ∃ hx : Φ x ∉ range K, ‖pointRows x‖ = ‖physicalRows ⟨Φ x,hx⟩‖ :=
    hUae.mono (fun x hx => ⟨hAvoid x hx, hRowNorm x hx (hAvoid x hx)⟩)
  obtain ⟨hPoint, hRowInt⟩ := measure_cover_l2 n Φ ν μ V hΦmeas hMap pointRows physicalRows
    hPointMeas hPhys hNormAe
  refine ⟨hPoint, MemLp.restrict V hPhys, hRowNorm, hRowInt, ?_⟩
  intro χ C aMax dMax hχ hC hCW hZero hA hB hSize O hO hOW hOne
  obtain ⟨_, _, _, _, hF, _, hResult⟩ :=
    the_same_original_end_axis_arclength_cutoff_has_its_actual_flat_graph_estimate K c R hR
      α χ C hSmooth hχ hC hCW hZero hX hY aMax dMax hA hB hSize
  let hYOn : MemLp Y 2 ((volume : Measure E).restrict O) :=
    hY.mono_measure (Measure.restrict_mono hOW le_rfl)
  have hCut := (hResult O hO hOW hOne).2
  change ‖hYOn.toLp Y‖ ≤ aMax * ‖hF.toLp pointRows‖ + 4 * dMax * ‖hX.toLp X‖ at hCut
  rw [← hRowInt, ← hXInt, sqrt_l2_integral hYOn, sqrt_l2_integral hF, sqrt_l2_integral hX]
  exact hCut

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy
