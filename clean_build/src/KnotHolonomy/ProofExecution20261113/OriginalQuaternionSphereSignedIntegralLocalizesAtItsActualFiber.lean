import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereRegularFiberHasCommonInverseSheets
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume
import KnotHolonomy.ProofExecution20261113.CommonThreeDimensionalInverseSheetsGiveSignedIntegral
import KnotHolonomy.ProofExecution20261113.ExactZeroMassDensityOnOriginalQuaternionSphere
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSpherePullbackOfAnExactThreeForm

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113 Manifold
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval Matrix Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereSignedIntegralLocalizesAtItsActualFiber

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B821:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7cf76dbe5287_B821_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B821" then
    IO.FS.withFile "B821_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X := S4StereographicMetric.E4
private abbrev Z := EuclideanSpace ℝ (Fin 3)
private abbrev sphere := Metric.sphere (0 : X) 1
private abbrev S := ↥sphere
private abbrev σ := (volume : Measure X).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev c (i : Fin 3) : Z := EuclideanSpace.single i (1 : ℝ)
private abbrev hscale (z : Z) : ℝ := 2 / (1 + ‖z‖ ^ 2)
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev D (F : X → X) (x : X) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => (fderiv ℝ F x (b j)) i + F x i * x j)).det

private abbrev ambient (e : OpenPartialHomeomorph Z S) (z : Z) : X := (e z : S)
private abbrev columns (x : X) (v : Fin 3 → X) : M4 :=
  Matrix.of (fun i j : Fin 4 => (Fin.cases (motive := fun _ => X) x v j) i)

private structure PositiveChart where
  e : OpenPartialHomeomorph Z S
  source : e.source = univ
  smooth : ContMDiff 𝓘(ℝ, Z) (𝓡 3) ∞ e
  smoothInv : ContMDiffOn (𝓡 3) 𝓘(ℝ, Z) ∞ e.symm e.target
  determinant : ∀ z, (columns (ambient e z) (fun i => fderiv ℝ (ambient e) z (c i))).det =
    hscale z ^ 3
  measure : Measure.map e ((volume : Measure Z).withDensity
    (fun z => ENNReal.ofReal (hscale z ^ 3))) = σ

private theorem choose_chart (y : S) : ∃ C : PositiveChart, y ∈ C.e.target := by
  let side : Bool := !decide ((y : X) 0 = (1 : ℝ))
  obtain ⟨e, hs, ht, he, hsmooth, hinv, hdet, hm⟩ :=
    OriginalQuaternionSphereHasPositiveStereographicVolume.the_original_quaternion_sphere_has_its_positive_stereographic_volume side
  refine ⟨⟨e, hs, hsmooth, hinv, ?_, hm⟩, ?_⟩
  · have he' := funext he
    intro z
    unfold ambient
    rw [he', he z]
    exact hdet z
  · rw [ht]
    change (y : X) 0 ≠ if side then (1 : ℝ) else -1
    by_cases h : (y : X) 0 = 1
    · norm_num [side, h]
    · simp [side, h]

private theorem PositiveChart.mem_source (C : PositiveChart) (z : Z) : z ∈ C.e.source := by
  simp [C.source]

private theorem PositiveChart.ambient_smooth (C : PositiveChart) : ContDiff ℝ ∞ (ambient C.e) :=
  ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := X)).comp C.smooth).contDiff

private theorem scale_pos (z : Z) : 0 < hscale z := by positivity

private theorem scale_smooth : ContDiff ℝ ∞ hscale :=
  contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun z => by positivity)

private theorem integrable_continuous {a : S → ℝ} (ha : Continuous a) : Integrable a σ :=
  ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

private theorem chart_integral (C : PositiveChart) (U : Set S) (hU : MeasurableSet U)
    (a : S → ℝ) (ha : Continuous a) :
    (∫ p in U, a p ∂σ) = ∫ z in C.e ⁻¹' U, hscale z ^ 3 * a (C.e z) ∂(volume : Measure Z) := by
  let w := fun z : Z => ENNReal.ofReal (hscale z ^ 3)
  let μ : Measure Z := (volume : Measure Z)
  have he := C.smooth.continuous.measurable
  have hpre : MeasurableSet (C.e ⁻¹' U) := he hU
  have hw : Measurable w := (scale_smooth.continuous.pow 3).measurable.ennreal_ofReal
  have hmap : σ.restrict U =
      Measure.map C.e ((μ.restrict (C.e ⁻¹' U)).withDensity w) := by
    rw [← C.measure, Measure.restrict_map he hU, restrict_withDensity hpre]
  rw [hmap, integral_map he.aemeasurable ha.stronglyMeasurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (ENNReal.ofReal (hscale z ^ 3)).toReal • a (C.e z) = _
    rw [ENNReal.toReal_ofReal (pow_nonneg (scale_pos z).le _), smul_eq_mul]

private theorem chart_open_image (C : PositiveChart) (B : Set Z) (hB : IsOpen B) :
    IsOpen (C.e '' B) := by
  apply C.e.isOpen_image_of_subset_source hB
  rw [C.source]
  exact subset_univ _

private theorem chart_preimage_image (C : PositiveChart) (B : Set Z) : C.e ⁻¹' (C.e '' B) = B := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    exact (C.e.injOn (C.mem_source w) (C.mem_source z) he) ▸ hw
  · intro hz
    exact mem_image_of_mem _ hz

private theorem chart_coord_smooth (C T : PositiveChart) {f : S → S}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    ContDiffOn ℝ ∞ (fun z => T.e.symm (f (C.e z))) ((f ∘ C.e) ⁻¹' T.e.target) :=
  (T.smoothInv.comp (hf.comp C.smooth).contMDiffOn (fun _ hz => hz)).contDiffOn

private theorem positive_mass_bump (C : PositiveChart) {y : S} {U : Set S}
    (hy : y ∈ U) (hU : IsOpen U) (hsub : U ⊆ C.e.target) :
    ∃ a : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a ∧
      tsupport a ⊆ U ∧ (∫ p : S, a p ∂σ) = 1 := by
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) y).mem_iff.mp (hU.mem_nhds hy)
  let g : Z → ℝ := fun z => hscale z ^ 3 * χ (C.e z)
  have hpos : 0 < g (C.e.symm y) := by
    change 0 < hscale (C.e.symm y) ^ 3 * χ (C.e (C.e.symm y))
    rw [C.e.right_inv (hsub hy), χ.eq_one]
    positivity
  have hcont : Continuous g :=
    (scale_smooth.continuous.pow 3).mul (χ.contMDiff.continuous.comp C.smooth.continuous)
  have hOpen : IsOpen (Function.support g) := hcont.isOpen_support
  have hnonempty : (Function.support g).Nonempty := ⟨C.e.symm y, ne_of_gt hpos⟩
  have hcompact : HasCompactSupport g := by
    have h : IsCompact (C.e.symm '' tsupport χ) :=
      (HasCompactSupport.of_compactSpace (χ : S → ℝ)).image_of_continuousOn
        (C.e.continuousOn_symm.mono (hχ.trans hsub))
    apply HasCompactSupport.of_support_subset_isCompact h
    intro z hz
    have hk : χ (C.e z) ≠ 0 := by
      intro he
      exact hz (by simp [g, he])
    exact ⟨C.e z, subset_tsupport χ hk, C.e.left_inv (C.mem_source z)⟩
  have hInt : Integrable g (volume : Measure Z) := hcont.integrable_of_hasCompactSupport hcompact
  have hgpos : 0 < ∫ z, g z ∂(volume : Measure Z) :=
    (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (pow_nonneg (scale_pos z).le _) (χ.nonneg)) hInt).2
      (hOpen.measure_pos (volume : Measure Z) hnonempty)
  let m := ∫ p : S, χ p ∂σ
  have hm : 0 < m := by
    have h := chart_integral C univ MeasurableSet.univ χ χ.contMDiff.continuous
    simp only [Measure.restrict_univ, Set.preimage_univ] at h
    change 0 < ∫ p : S, χ p ∂σ
    rw [h]
    exact hgpos
  let a := fun p => m⁻¹ * χ p
  refine ⟨a, contMDiff_const.mul χ.contMDiff, ?_, ?_⟩
  · apply subset_trans _ hχ
    apply closure_mono
    intro p hp
    by_contra ht
    exact hp (by simp [a, Function.notMem_support.mp ht])
  · change (∫ p : S, m⁻¹ * χ p ∂σ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

private theorem signed_zero_mass {O : Set X} {F : X → X} {f : S → S}
    (hO : IsOpen O) (hEq : sphere ⊆ O) (hSphere : MapsTo F O sphere)
    (hF : ContDiffOn ℝ ∞ F O) (hread : ∀ u : S, F u = (f u : X))
    {a : S → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hzero : (∫ u : S, a u ∂σ) = 0) :
    (∫ u : S, D F u * a (f u) ∂σ) = 0 := by
  obtain ⟨T, hT, hSkew, hValue⟩ :=
    ExactZeroMassDensityOnOriginalQuaternionSphere.the_original_quaternion_sphere_zero_mass_density_is_an_exact_three_form
      a ha hzero
  let P : Set X := {x | x ≠ 0}
  have hOP : IsOpen P := isOpen_compl_singleton
  have hMap : MapsTo F O P := by
    intro x hx hz
    have h := mem_sphere_zero_iff_norm.mp (hSphere hx)
    simp [hz] at h
  have hPull :=
    OriginalQuaternionSpherePullbackOfAnExactThreeForm.the_original_quaternion_sphere_signed_pullback_of_an_exact_three_form
      O P F T hO hOP hEq hMap hSphere hF hT hSkew
  let c₀ (i j k : Fin 4) (x : X) := fderiv ℝ (T j k) x (b i) -
    fderiv ℝ (T i k) x (b j) + fderiv ℝ (T i j) x (b k)
  let flux (x : X) : ℂ := (x 0 : ℂ) * c₀ 1 2 3 x - (x 1 : ℂ) * c₀ 0 2 3 x +
    (x 2 : ℂ) * c₀ 0 1 3 x - (x 3 : ℂ) * c₀ 0 1 2 x
  have hSame : (fun u : S => (D F u : ℂ) * flux (F u)) =
      fun u : S => (D F u : ℂ) * (a (f u) : ℂ) := by
    funext u
    rw [hread u]
    exact congrArg ((D F u : ℂ) * ·) (hValue (f u))
  have hI : Integrable (fun u : S => (D F u : ℂ) * flux (F u)) σ := hPull.2.2.2.1
  have hd : (∫ u : S, (D F u : ℂ) * flux (F u) ∂σ) = 0 := hPull.2.2.2.2
  have hI' : Integrable (fun u : S => (D F u : ℂ) * (a (f u) : ℂ)) σ := hSame ▸ hI
  have hd' : (∫ u : S, (D F u : ℂ) * (a (f u) : ℂ) ∂σ) = 0 :=
    congrArg (fun h : S → ℂ => ∫ u : S, h u ∂σ) hSame ▸ hd
  have hr := integral_re hI'
  rw [hd'] at hr
  change (∫ u : S, ((D F u : ℂ) * (a (f u) : ℂ)).re ∂σ) = (0 : ℂ).re at hr
  simpa only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hr

run_cmd recordBoundary "POSITIVE_CHART_MEASURE_AND_SAME_ZERO_MASS_PULLBACK"

private theorem sum_basis₄ (v : X) : (∑ i : Fin 4, v i • b i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem sum_basis₃ (v : Z) : (∑ i : Fin 3, v i • c i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

private theorem dot_exact (u v : X) : (∑ i : Fin 4, u i * v i) = inner ℝ u v := by
  calc
    _ = inner ℝ u (∑ i : Fin 4, v i • b i) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [real_inner_smul_right, S4StereographicMetric.basis, EuclideanSpace.inner_single_right, mul_comm]
    _ = _ := by rw [sum_basis₄]

private theorem tangent_to_unit_sphere {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set Y} (hO : IsOpen O) {g : Y → X} {x : Y} (hx : x ∈ O)
    (hg : DifferentiableAt ℝ g x) (hs : MapsTo g O sphere) (v : Y) :
    inner ℝ (g x) (fderiv ℝ g x v) = 0 := by
  have hGerm : (fun z => ‖g z‖ ^ 2) =ᶠ[𝓝 x] fun _ : Y => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    simp [mem_sphere_zero_iff_norm.mp (hs hz)]
  have hD := ((hasStrictFDerivAt_norm_sq (g x)).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ‖g z‖ ^ 2) x = _ at hD
  have hZero : fderiv ℝ (fun _ : Y => (1 : ℝ)) x = 0 := by simp
  rw [hGerm.fderiv_eq, hZero] at hD
  have hApply := congrArg (fun L : Y →L[ℝ] ℝ => L v) hD
  simp only [zero_apply, ContinuousLinearMap.comp_apply, two_smul, add_apply] at hApply
  change 0 = inner ℝ (g x) (fderiv ℝ g x v) + inner ℝ (g x) (fderiv ℝ g x v) at hApply
  linarith [hApply]

private abbrev corrected (F : X → X) (x : X) : M4 :=
  Matrix.of fun i j => (fderiv ℝ F x (b j)) i + F x i * x j

private theorem corrected_eval (F : X → X) (x v : X) (i : Fin 4) :
    (∑ j : Fin 4, corrected F x i j * v j) = (fderiv ℝ F x v) i + F x i * inner ℝ x v := by
  let L := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ F x)
  have h := congrArg L (sum_basis₄ v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ j : Fin 4, v j * (fderiv ℝ F x (b j)) i) = (fderiv ℝ F x v) i at h
  simp only [corrected, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, dot_exact]
  congr 1
  simpa only [mul_comm] using h

private theorem all_tangent_det (y : X) (hy : ‖y‖ = 1) (v : Fin 4 → X)
    (hv : ∀ j, inner ℝ y (v j) = 0) :
    (Matrix.of (fun i j => (v j) i) : M4).det = 0 := by
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => y i, ?_, ?_⟩
  · intro h
    have hz : y = 0 := WithLp.ofLp_injective 2 h
    rw [hz, norm_zero] at hy
    norm_num at hy
  · funext j
    change (∑ i : Fin 4, y i * (v j) i) = 0
    rw [dot_exact, hv]

private abbrev coordMatrix (L : Z →L[ℝ] Z) : M3 :=
  Matrix.of fun i j => (L (c j)) i

private theorem det_coordMatrix (L : Z →L[ℝ] Z) :
    (coordMatrix L).det = L.det := by
  let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : coordMatrix L = LinearMap.toMatrix basis basis L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change L (c j) i = basis.repr (L (basis j)) i
    simp [basis, c, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [he, LinearMap.det_toMatrix]

private abbrev firstBlock (L : Z →L[ℝ] Z) : M4 := Matrix.of fun i j =>
  Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k : Fin 3 => Fin.cases 0 (fun l : Fin 3 => (L (c l)) k) j) i

private theorem det_firstBlock (L : Z →L[ℝ] Z) : (firstBlock L).det = L.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [firstBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact det_coordMatrix L

private theorem frame_product (y : X) (L : Z →L[ℝ] X) (G : Z →L[ℝ] Z) :
    columns y (fun i => L (c i)) * firstBlock G = columns y (fun i => L (G (c i))) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [columns, firstBlock]
  · have h := congrArg ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp L) (sum_basis₃ (G (c k)))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ l : Fin 3, (G (c k)) l * L (c l) i) = L (G (c k)) i at h
    simpa only [columns, firstBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_mul, zero_add, mul_comm] using h

private theorem column_zero_split (y v : X) (w : Fin 3 → X) :
    (columns (y + v) w).det = (columns y w).det + (columns v w).det := by
  let A := columns y w
  have h (z : X) : columns z w = A.updateCol 0 (fun i => z i) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [columns]
    · rw [Matrix.updateCol_ne (Fin.succ_ne_zero k)]
      rfl
  have hsum : (fun i : Fin 4 => (y + v) i) = (fun i : Fin 4 => y i) + (fun i : Fin 4 => v i) := rfl
  rw [h _, h y, h v, hsum, Matrix.det_updateCol_add]

private theorem chart_jacobian {O : Set X} {F : X → X} {f : S → S}
    (hO : IsOpen O) (hEq : sphere ⊆ O) (hSphere : MapsTo F O sphere)
    (hF : ContDiffOn ℝ ∞ F O) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hread : ∀ u : S, F u = (f u : X)) (C T : PositiveChart)
    (x : Z) (hx : f (C.e x) ∈ T.e.target) :
    let G := fun z => T.e.symm (f (C.e z))
    D F (C.e x) * hscale x ^ 3 = (fderiv ℝ G x).det * hscale (G x) ^ 3 := by
  intro G
  let p := ambient C.e x
  let y := ambient T.e (G x)
  let L := fderiv ℝ (ambient C.e) x
  let R := fderiv ℝ (ambient T.e) (G x)
  let J := fderiv ℝ F p
  let Q := fderiv ℝ G x
  have hpy : F p = y := (hread (C.e x)).trans (congrArg Subtype.val (T.e.right_inv hx)).symm
  have hxO : p ∈ O := hEq (C.e x).property
  have hdf : DifferentiableAt ℝ F p := ((hF p hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
  have hOpen : IsOpen ((f ∘ C.e) ⁻¹' T.e.target) :=
    T.e.open_target.preimage (hf.continuous.comp C.smooth.continuous)
  have hG : DifferentiableAt ℝ G x :=
    ((chart_coord_smooth C T hf x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hGerm : (fun z => F (ambient C.e z)) =ᶠ[𝓝 x] fun z => ambient T.e (G z) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact (hread (C.e z)).trans (congrArg Subtype.val (T.e.right_inv hz)).symm
  have hComp : J.comp L = R.comp Q := by
    rw [← (hdf.hasFDerivAt.comp x (C.ambient_smooth.differentiable (by simp) x).hasFDerivAt).fderiv,
      ← ((T.ambient_smooth.differentiable (by simp) (G x)).hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
    exact hGerm.fderiv_eq
  have hClm (i : Fin 3) : J (L (c i)) = R (Q (c i)) :=
    congrArg (fun D : Z →L[ℝ] X => D (c i)) hComp
  have hnorm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (C.e x).property
  have hynorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (T.e (G x)).property
  have htan (v : X) : inner ℝ y (J v) = 0 := by
    rw [← hpy]
    exact tangent_to_unit_sphere hO hxO hdf hSphere v
  have hsource (v : Z) : inner ℝ p (L v) = 0 :=
    tangent_to_unit_sphere isOpen_univ (mem_univ x)
      (C.ambient_smooth.differentiable (by simp) x) (fun z _ => (C.e z).property) v
  have hnormal : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hmatrix : corrected F p * columns p (fun i => L (c i)) =
      columns (y + J p) (fun i => J (L (c i))) := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · change (∑ l : Fin 4, corrected F p i l * p l) = (y + J p) i
      rw [corrected_eval, hnormal, hpy, mul_one]
      change J p i + y i = y i + J p i
      exact add_comm _ _
    · change (∑ l : Fin 4, corrected F p i l * L (c k) l) = J (L (c k)) i
      rw [corrected_eval, hsource, mul_zero, add_zero]
  have hzero : (columns (J p) (fun i => J (L (c i)))).det = 0 :=
    all_tangent_det y hynorm _ (fun j => Fin.cases (htan p) (fun i => htan (L (c i))) j)
  calc
    _ = (corrected F p * columns p (fun i => L (c i))).det := by
      rw [Matrix.det_mul, C.determinant x]
    _ = (columns y (fun i => R (Q (c i)))).det := by
      have hh : (fun i : Fin 3 => J (L (c i))) = fun i : Fin 3 => R (Q (c i)) := funext hClm
      rw [hmatrix, column_zero_split, hzero, add_zero, hh]
    _ = _ := by rw [← frame_product y R Q, Matrix.det_mul, det_firstBlock, T.determinant (G x), mul_comm]

private theorem PositiveChart.mdiff (C : PositiveChart) : C.e.MDifferentiable 𝓘(ℝ, Z) (𝓡 3) :=
  ⟨C.smooth.contMDiffOn.mdifferentiableOn (by simp), C.smoothInv.mdifferentiableOn (by simp)⟩

private theorem center_derivative_nonzero (C T : PositiveChart) {f : S → S}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (x : Z) (hx : f (C.e x) ∈ T.e.target)
    (hreg : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f (C.e x))) :
    (fderiv ℝ (fun z => T.e.symm (f (C.e z))) x).det ≠ 0 := by
  have hC := C.mdiff.mdifferentiableAt (C.mem_source x)
  have hT := T.mdiff.mdifferentiableAt_symm hx
  have hF := hf.mdifferentiableAt (by simp) (x := C.e x)
  have hComp := mfderiv_comp x hT (hF.comp x hC)
  rw [mfderiv_eq_fderiv, mfderiv_comp x hF hC] at hComp
  have hBij : Function.Bijective (fderiv ℝ (fun z => T.e.symm (f (C.e z))) x) := by
    change Function.Bijective (fderiv ℝ (T.e.symm ∘ (f ∘ C.e)) x)
    have hc : fderiv ℝ (T.e.symm ∘ (f ∘ C.e)) x = _ := hComp
    rw [hc]
    exact (T.mdiff.symm.mfderiv_bijective hx).comp (hreg.comp (C.mdiff.mfderiv_bijective (C.mem_source x)))
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hBij.injective)

private theorem continuous_D {O : Set X} (hO : IsOpen O) {F : X → X}
    (hF : ContDiffOn ℝ ∞ F O) : ContinuousOn (D F) O := by
  apply (continuous_id.matrix_det).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  have h : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (b j)) O :=
    (hF.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  let ci : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
  let cj : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) j
  exact (ci.continuous.comp_continuousOn h.continuousOn).add
    ((ci.continuous.comp_continuousOn hF.continuousOn).mul cj.continuous.continuousOn)

run_cmd recordBoundary "SAME_POSITIVE_CHART_JACOBIAN_AND_NO_RADIAL_ASSUMPTION"

private theorem continuous_surface_D {O : Set X} {F : X → X} (hO : IsOpen O)
    (hEq : sphere ⊆ O) (hF : ContDiffOn ℝ ∞ F O) : Continuous (fun u : S => D F u) :=
  continuousOn_univ.mp ((continuous_D hO hF).comp continuous_subtype_val.continuousOn
    (fun u _ => hEq u.property))

private theorem integral_restrict_support {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (U : Set Y) (hU : MeasurableSet U) {a : Y → ℝ} (ha : ∀ u ∉ U, a u = 0) :
    (∫ u in U, a u ∂μ) = ∫ u, a u ∂μ := by
  rw [← integral_indicator hU]
  congr 1
  ext u
  by_cases h : u ∈ U
  · simp [h]
  · simp [h, ha u h]

private abbrev signInt (d : ℝ) : ℤ := if 0 < d then 1 else -1

private theorem same_sign_from_scale {s t p q : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : p * s = q * t) : signInt p = signInt q := by
  have hpq : (0 < p) ↔ 0 < q := by
    rw [← mul_pos_iff_of_pos_right hs, h, mul_pos_iff_of_pos_right ht]
  by_cases hp : 0 < p
  · simp [signInt, hp, hpq.mp hp]
  · have hq : ¬ 0 < q := fun h => hp (hpq.mpr h)
    simp [signInt, hp, hq]

private theorem rescale_sign {s t p q : ℝ} (hs : 0 < s) (ht : 0 < t) (h : p * s = q * t)
    (ε : ℤ) (he : q = (ε : ℝ) * |q|) : p = (ε : ℝ) * |p| := by
  have ha : |p| * s = |q| * t := by
    simpa only [abs_mul, abs_of_pos hs, abs_of_pos ht] using congrArg abs h
  apply mul_right_cancel₀ hs.ne'
  calc
    _ = q * t := h
    _ = _ := by conv_lhs => rw [he]; rw [mul_assoc, ← ha, ← mul_assoc]

private theorem coordinate_sheet (C T : PositiveChart)
    (e : OpenPartialHomeomorph S S) (B : Set Z) (hB : IsPreconnected B)
    (hEt : e.target = T.e '' B) (hEs : e.source ⊆ C.e.target) :
    let E := (C.e.trans e).trans T.e.symm
    E.target = B ∧ E.source = C.e ⁻¹' e.source ∧ IsPreconnected E.source := by
  intro E
  have hT : e.target ⊆ T.e.target := by
    rw [hEt]
    exact image_subset_iff.mpr (fun z _ => T.e.map_source (T.mem_source z))
  have hCtarget : (C.e.trans e).target = e.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr fun u hu => hEs (e.map_target hu)
  have hsource : E.source = C.e ⁻¹' e.source := by
    change ((C.e.trans e).trans T.e.symm).source = _
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, C.source,
      univ_inter, OpenPartialHomeomorph.symm_source]
    exact inter_eq_left.mpr fun z hz => hT (e.map_source hz)
  have htarget : E.target = B := by
    change ((C.e.trans e).trans T.e.symm).target = _
    rw [OpenPartialHomeomorph.trans_target'', OpenPartialHomeomorph.symm_source, hCtarget,
      inter_eq_right.mpr hT, hEt, image_image]
    have hInv : EqOn (T.e.symm ∘ T.e) id B := fun z _ => T.e.left_inv (T.mem_source z)
    change (T.e.symm ∘ T.e) '' B = B
    rw [hInv.image_eq, image_id]
  have hConn : IsPreconnected E.source := by
    have him : E.symm '' B = E.source := by rw [← htarget, E.symm_image_target_eq_source]
    rw [← him]
    exact hB.image E.symm (htarget ▸ E.continuousOn_symm)
  exact ⟨htarget, hsource, hConn⟩

private theorem one_sheet_signed_integral {O : Set X} {F : X → X} {f : S → S}
    (hO : IsOpen O) (hEq : sphere ⊆ O) (hSphere : MapsTo F O sphere) (hF : ContDiffOn ℝ ∞ F O)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hread : ∀ u : S, F u = (f u : X))
    (C T : PositiveChart) (z₀ : Z) (r : ℝ)
    (e : OpenPartialHomeomorph S S) (hEt : e.target = T.e '' Metric.ball z₀ r)
    (hEs : e.source ⊆ C.e.target) (hAgree : EqOn e f e.source)
    (p : S) (hp : p ∈ e.source) (hnz : ∀ u ∈ e.source, D F u ≠ 0)
    (β : S → ℝ) (hβ : Continuous β) :
    (∀ u ∈ e.source, D F u = (signInt (D F p) : ℝ) * |D F u|) ∧
    (∫ u in e.source, D F u * β (f u) ∂σ) =
      (signInt (D F p) : ℝ) * (∫ u in e.target, β u ∂σ) := by
  let B := Metric.ball z₀ r
  let E := (C.e.trans e).trans T.e.symm
  let G := fun z => T.e.symm (f (C.e z))
  let center := C.e.symm p
  have hpc : C.e center = p := C.e.right_inv (hEs hp)
  obtain ⟨hTarget, hSource, hConn⟩ := coordinate_sheet C T e B (convex_ball z₀ r).isPreconnected hEt hEs
  have hCent : center ∈ E.source := by
    rw [hSource]
    change C.e center ∈ e.source
    rw [hpc]
    exact hp
  have hPre (z : Z) (hz : z ∈ E.source) : C.e z ∈ e.source := by
    change z ∈ C.e ⁻¹' e.source
    rwa [← hSource]
  have hT : e.target ⊆ T.e.target := by
    rw [hEt]
    exact image_subset_iff.mpr (fun z _ => T.e.map_source (T.mem_source z))
  have hMap (z : Z) (hz : z ∈ E.source) : f (C.e z) ∈ T.e.target :=
    hAgree (hPre z hz) ▸ hT (e.map_source (hPre z hz))
  have hGeo (z : Z) (hz : z ∈ E.source) :
      D F (C.e z) * hscale z ^ 3 = (fderiv ℝ G z).det * hscale (G z) ^ 3 :=
    chart_jacobian hO hEq hSphere hF hf hread C T z (hMap z hz)
  have hDiff : ContDiffOn ℝ 1 G E.source :=
    ((chart_coord_smooth C T hf).mono hMap).of_le (by simp)
  have hAgreeE : EqOn E G E.source := by
    intro z hz
    change T.e.symm (e (C.e z)) = T.e.symm (f (C.e z))
    rw [hAgree (hPre z hz)]
  have hNz (z : Z) (hz : z ∈ E.source) : (fderiv ℝ G z).det ≠ 0 := by
    intro he
    have hne := mul_ne_zero (hnz _ (hPre z hz)) (pow_ne_zero 3 (scale_pos z).ne')
    exact hne ((hGeo z hz).trans (by rw [he, zero_mul]))
  have hSigned :=
    CommonThreeDimensionalInverseSheetsGiveSignedIntegral.common_three_dimensional_inverse_sheets_give_their_signed_integral
      1 B (fun _ => E) (fun _ => G) (fun _ => center)
      (fun _ => ⟨hTarget, hCent, hConn, hAgreeE, hDiff, hNz⟩)
  have hε : signInt (D F p) = signInt (fderiv ℝ G center).det := by
    rw [← hpc]
    exact same_sign_from_scale (pow_pos (scale_pos center) _) (pow_pos (scale_pos (G center)) _) (hGeo center hCent)
  refine ⟨?_, ?_⟩
  · intro u hu
    let z := C.e.symm u
    have hzU : C.e z = u := C.e.right_inv (hEs hu)
    have hz : z ∈ E.source := by
      rw [hSource]
      change C.e z ∈ e.source
      rwa [hzU]
    have h := hSigned.1 (0 : Fin 1) z hz
    change (fderiv ℝ G z).det = (signInt (fderiv ℝ G center).det : ℝ) * |(fderiv ℝ G z).det| at h
    rw [← hε] at h
    have hs := rescale_sign (pow_pos (scale_pos z) _) (pow_pos (scale_pos (G z)) _)
      (hGeo z hz) (signInt (D F p)) h
    rwa [hzU] at hs
  · let a : Z → ℝ := fun y => hscale y ^ 3 * β (T.e y)
    have ha : Continuous a := (scale_smooth.continuous.pow 3).mul (hβ.comp T.smooth.continuous)
    have haI : IntegrableOn a B (volume : Measure Z) :=
      (ha.continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
        Metric.ball_subset_closedBall
    have hI := (hSigned.2 a haI).2
    have hOne :
        (∫ z in E.source, (fderiv ℝ G z).det * a (G z) ∂(volume : Measure Z)) =
          (signInt (D F p) : ℝ) * (∫ z in B, a z ∂(volume : Measure Z)) := by
      rw [hε]
      simpa only [Fin.sum_univ_one] using hI
    have hfun : Continuous (fun u : S => D F u * β (f u)) :=
      (continuous_surface_D hO hEq hF).mul (hβ.comp hf.continuous)
    rw [chart_integral C _ e.open_source.measurableSet _ hfun,
      chart_integral T _ e.open_target.measurableSet _ hβ, hEt, chart_preimage_image,
      ← hSource, ← hOne]
    apply setIntegral_congr_fun E.open_source.measurableSet
    intro z hz
    have hv : T.e (G z) = f (C.e z) := T.e.right_inv (hMap z hz)
    change hscale z ^ 3 * (D F (C.e z) * β (f (C.e z))) =
      (fderiv ℝ G z).det * (hscale (G z) ^ 3 * β (T.e (G z)))
    rw [hv, ← mul_assoc, ← mul_assoc, mul_comm (hscale z ^ 3), hGeo z hz]

run_cmd recordBoundary "ACTUAL_CONNECTED_SHEET_SIGN_AND_HAAR_SUBSTITUTION"


theorem the_original_quaternion_sphere_signed_integral_localizes_at_its_actual_fiber :
let E4 := S4StereographicMetric.E4;
let eq := Metric.sphere (0 : E4) 1;
let S := ↥eq;
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
∀ (O : Set E4) (F : E4 → E4) (f : S → S) (U : Set S),
  IsOpen O → eq ⊆ O → MapsTo F O eq →
  ContDiffOn ℝ ∞ F O → ContMDiff (𝓡 3) (𝓡 3) ∞ f →
  (∀ u : S, F u = (f u : E4)) → IsOpen U → U.Nonempty →
  let D := fun x : E4 =>
    Matrix.det (Matrix.of fun (i j : Fin 4) =>
      (fderiv ℝ F x (b j)) i + F x i * x j);
  ∃ (y : S) (W : Set S), y ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
    let V := f ⁻¹' ({y} : Set S);
    ∃ hV : V.Finite,
      letI : Fintype V := hV.fintype;
      ∃ e : V → OpenPartialHomeomorph S S,
        (∀ x : V, (x : S) ∈ (e x).source ∧ (e x).target = W ∧
          (e x) x = y ∧ EqOn (e x) f (e x).source ∧
          ∀ u ∈ (e x).source, D u ≠ 0) ∧
        Pairwise (fun x z : V => Disjoint (e x).source (e z).source) ∧
        f ⁻¹' W = ⋃ x : V, (e x).source ∧
        let ε := fun x : V => if 0 < D (x : S) then (1 : ℤ) else -1;
        (∀ x : V, ∀ u ∈ (e x).source, D u = (ε x : ℝ) * |D u|) ∧
        ∀ a : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a →
          Integrable a σ ∧ Integrable (fun u : S => D u * a (f u)) σ ∧
          (∫ u : S, D u * a (f u) ∂σ) = ((∑ x : V, ε x : ℤ) : ℝ) *
            (∫ u : S, a u ∂σ) := by
  intro E4 eq S₀ area basis O F f U hO hEq hSphere hF hf hRead hU hNonempty D₀
  have hSheets := OriginalQuaternionSphereRegularFiberHasCommonInverseSheets.original_quaternion_sphere_regular_fiber_has_common_inverse_sheets
    f U hf hU hNonempty
  obtain ⟨y, W₀, hy₀, hW₀, hW₀U, -, hV, e₀, h₀, hDis₀, hUnion₀⟩ := hSheets
  let V := f ⁻¹' ({y} : Set S)
  let _ : Fintype V := hV.fintype
  obtain ⟨T, hyT⟩ := choose_chart y
  have hCharts : ∀ x : V, ∃ C : PositiveChart, (x : S) ∈ C.e.target := fun x => choose_chart x
  choose C hC using hCharts
  have hFiber (x : V) : f (x : S) = y := mem_singleton_iff.mp x.property
  have hDC : Continuous (fun u : S => D F u) := continuous_surface_D hO hEq hF
  have hD₀ (x : V) : D F (x : S) ≠ 0 := by
    let z := (C x).e.symm x
    have hz : (C x).e z = x := (C x).e.right_inv (hC x)
    have ht : f ((C x).e z) ∈ T.e.target := by rwa [hz, hFiber]
    have hB : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f ((C x).e z)) := by
      rw [hz]
      exact (h₀ x).1
    have hnz := center_derivative_nonzero (C x) T hf z ht hB
    have hJ := chart_jacobian hO hEq hSphere hF hf hRead (C x) T z ht
    rw [hz] at hJ
    intro he
    rw [he, zero_mul] at hJ
    exact mul_ne_zero hnz (pow_ne_zero _ (scale_pos _).ne') hJ.symm
  let good (x : V) : Set S := (e₀ x).source ∩ ((C x).e.target ∩ {p : S | D F p ≠ 0})
  have hGood (x : V) : IsOpen (good x) :=
    (e₀ x).open_source.inter ((C x).e.open_target.inter ((show IsOpen {t : ℝ | t ≠ 0} from isOpen_ne).preimage hDC))
  have hMemGood (x : V) : (x : S) ∈ good x :=
    ⟨(h₀ x).2.1, hC x, hD₀ x⟩
  let goodTarget (x : V) := e₀ x '' good x
  have hGoodT (x : V) : IsOpen (goodTarget x) :=
    (e₀ x).isOpen_image_of_subset_source (hGood x) inter_subset_left
  have hYGood (x : V) : y ∈ goodTarget x :=
    ⟨x, hMemGood x, (h₀ x).2.2.2.1⟩
  let N := W₀ ∩ (T.e.target ∩ ⋂ x : V, goodTarget x)
  have hN : IsOpen N := hW₀.inter (T.e.open_target.inter (isOpen_iInter_of_finite hGoodT))
  have hyN : y ∈ N := ⟨hy₀, hyT, mem_iInter.mpr hYGood⟩
  let z₀ := T.e.symm y
  have hz₀ : T.e z₀ = y := T.e.right_inv hyT
  have hyPre : z₀ ∈ T.e ⁻¹' N := by
    change T.e z₀ ∈ N
    rwa [hz₀]
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hN.preimage T.smooth.continuous).mem_nhds hyPre)
  let B := Metric.ball z₀ r
  let W := T.e '' B
  have hy : y ∈ W := ⟨z₀, Metric.mem_ball_self hr, hz₀⟩
  have hW : IsOpen W := chart_open_image T B Metric.isOpen_ball
  have hWN : W ⊆ N := image_subset_iff.mpr hBall
  have hW0 : W ⊆ W₀ := hWN.trans inter_subset_left
  have hWT : W ⊆ T.e.target := fun p hp => (hWN hp).2.1
  let e (x : V) : OpenPartialHomeomorph S S := ((e₀ x).symm.restrOpen W hW).symm
  have het (x : V) : (e x).target = W :=
    inter_eq_right.mpr (by
      change W ⊆ (e₀ x).target
      rw [(h₀ x).2.2.1]
      exact hW0)
  have hes (x : V) : (e x).source = (e₀ x).source ∩ f ⁻¹' W := by
    change (e₀ x).source ∩ e₀ x ⁻¹' W = _
    ext u
    constructor <;> intro hu
    · refine ⟨hu.1, ?_⟩
      change f u ∈ W
      rw [← (h₀ x).2.2.2.2.1 hu.1]
      exact hu.2
    · refine ⟨hu.1, ?_⟩
      change e₀ x u ∈ W
      rw [(h₀ x).2.2.2.2.1 hu.1]
      exact hu.2
  have hAgree (x : V) : EqOn (e x) f (e x).source := by
    intro u hu
    have hz : u ∈ (e₀ x).source := ((hes x) ▸ hu).1
    exact (h₀ x).2.2.2.2.1 hz
  have hxSrc (x : V) : (x : S) ∈ (e x).source := by
    rw [hes]
    refine ⟨(h₀ x).2.1, ?_⟩
    change f (x : S) ∈ W
    rwa [hFiber x]
  have hGoodSrc (x : V) : (e x).source ⊆ good x := by
    intro u hu
    have hu₀ : u ∈ (e₀ x).source := ((hes x) ▸ hu).1
    have hfW : f u ∈ W := ((hes x) ▸ hu).2
    have hmem : f u ∈ goodTarget x := mem_iInter.mp (hWN hfW).2.2 x
    obtain ⟨v, hv, he⟩ := hmem
    have heq := (e₀ x).injOn hv.1 hu₀ (he.trans ((h₀ x).2.2.2.2.1 hu₀).symm)
    exact heq ▸ hv
  have hDis : Pairwise (fun x z : V => Disjoint (e x).source (e z).source) := by
    intro x z hz
    exact (hDis₀ hz).mono (fun u hu => (hGoodSrc x hu).1) (fun u hu => (hGoodSrc z hu).1)
  have hUnion : f ⁻¹' W = ⋃ x : V, (e x).source := by
    ext u
    constructor
    · intro hu
      have hu₀ : u ∈ f ⁻¹' W₀ := hW0 hu
      rw [hUnion₀] at hu₀
      obtain ⟨x, hx⟩ := mem_iUnion.mp hu₀
      exact mem_iUnion.mpr ⟨x, (hes x).symm ▸ ⟨hx, hu⟩⟩
    · intro hu
      obtain ⟨x, hx⟩ := mem_iUnion.mp hu
      exact ((hes x) ▸ hx).2
  obtain ⟨β, hβ, hβSupport, hβMass⟩ := positive_mass_bump T hy hW hWT
  have hβZero (u : S) (hu : u ∉ W) : β u = 0 := by
    by_contra hn
    exact hu (hβSupport (subset_tsupport β hn))
  have hβInt : (∫ u in W, β u ∂σ) = 1 :=
    (integral_restrict_support W hW.measurableSet hβZero).trans hβMass
  have hBoth (x : V) :=
    one_sheet_signed_integral hO hEq hSphere hF hf hRead (C x) T z₀ r (e x) (het x)
      (fun u hu => (hGoodSrc x hu).2.1) (hAgree x) x (hxSrc x)
      (fun u hu => (hGoodSrc x hu).2.2) β hβ.continuous
  let ε : V → ℤ := fun x => signInt (D F (x : S))
  let Nsign : ℝ := ((∑ x : V, ε x : ℤ) : ℝ)
  have hβSigned : (∫ u : S, D F u * β (f u) ∂σ) = Nsign := by
    have hβFun : Integrable (fun u : S => D F u * β (f u)) σ :=
      integrable_continuous (hDC.mul (hβ.continuous.comp hf.continuous))
    calc
      _ = ∫ u in f ⁻¹' W, D F u * β (f u) ∂σ :=
        (integral_restrict_support (f ⁻¹' W) (hf.continuous.measurable hW.measurableSet)
          (fun u hu => mul_eq_zero_of_right _ (hβZero (f u) hu))).symm
      _ = ∑ x : V, ∫ u in (e x).source, D F u * β (f u) ∂σ := by
        rw [hUnion]
        exact integral_iUnion_fintype (fun x => (e x).open_source.measurableSet) hDis
          (fun _ => hβFun.integrableOn)
      _ = ∑ x : V, (ε x : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [(hBoth x).2, het x, hβInt, mul_one]
      _ = _ := by simp only [Nsign, Int.cast_sum]
  refine ⟨y, W, hy, hW, hW0.trans hW₀U, hV, e, ?_, hDis, hUnion, ?_, ?_⟩
  · intro x
    exact ⟨hxSrc x, het x, (hAgree x (hxSrc x)).trans (hFiber x), hAgree x,
      fun u hu => (hGoodSrc x hu).2.2⟩
  · intro x u hu
    exact (hBoth x).1 u hu
  · intro a ha
    have haI : Integrable a σ := integrable_continuous ha.continuous
    have haSigned : Integrable (fun u : S => D F u * a (f u)) σ :=
      integrable_continuous (hDC.mul (ha.continuous.comp hf.continuous))
    refine ⟨haI, haSigned, ?_⟩
    let m := ∫ u : S, a u ∂σ
    let t : S → ℝ := fun u => a u - m * β u
    have hTI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t := ha.sub (contMDiff_const.mul hβ)
    have htMass : (∫ u : S, t u ∂σ) = 0 := by
      change ∫ u : S, (a u - m * β u) ∂σ = 0
      rw [integral_sub haI ((integrable_continuous hβ.continuous).const_mul _),
        integral_const_mul, hβMass, mul_one]
      exact sub_self m
    have hZero := signed_zero_mass hO hEq hSphere hF hRead hTI htMass
    have hsub : (fun u : S => D F u * t (f u)) =
        fun u : S => D F u * a (f u) - m * (D F u * β (f u)) := by
      funext u
      dsimp [t]
      ring
    rw [hsub, integral_sub haSigned, integral_const_mul, hβSigned] at hZero
    · exact (sub_eq_zero.mp hZero).trans (mul_comm _ _)
    · exact (integrable_continuous (hDC.mul (hβ.continuous.comp hf.continuous))).const_mul _

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereSignedIntegralLocalizesAtItsActualFiber
