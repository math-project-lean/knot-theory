import KnotHolonomy.ProofExecution20261113.OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarModesSatisfyTheirActualWeakEndEquations

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1108:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_286f17e8e009_B1108_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev tail : Set ℝ := Ioi 1
private abbrev Time := ↥tail
private abbrev dt := (volume : Measure ℝ)
private abbrev τ := dt.comap (Subtype.val : Time → ℝ)
private abbrev dtTail := dt.restrict tail
private abbrev timeTest (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ tail

private theorem time_sigmaFinite : SigmaFinite τ :=
  SigmaFinite.of_map τ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)

private theorem inner_time_interval {K : Set ℝ} (hK : IsCompact K) (hTail : K ⊆ tail) :
    ∃ l r : ℝ, 1 < l ∧ l < r ∧ K ⊆ Ioo l r := by
  by_cases hne : K.Nonempty
  · obtain ⟨l,hl,hlMin⟩ := hK.exists_isLeast hne
    obtain ⟨r,hr,hrMax⟩ := hK.exists_isGreatest hne
    have hL : 1 < l := hTail hl
    have hlr : l ≤ r := hlMin hr
    refine ⟨(1+l)/2, r+1, by linarith, by linarith, ?_⟩
    intro x hx
    have h₁ : l ≤ x := hlMin hx
    have h₂ : x ≤ r := hrMax hx
    exact ⟨by linarith, by linarith⟩
  · refine ⟨2,3,by norm_num,by norm_num,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

private theorem first_test {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (deriv ψ) := by
  have h : ContDiff ℝ (1+1) ψ := by convert hψ using 1; norm_num
  exact (contDiff_succ_iff_deriv.mp h).2.2

private theorem time_test_L2 {ψ : ℝ → ℝ} (h : timeTest ψ) :
    MemLp ψ 2 dt ∧ MemLp (deriv ψ) 2 dt ∧ MemLp (deriv (deriv ψ)) 2 dt := by
  have h₁ := first_test h.1
  exact ⟨h.1.continuous.memLp_of_hasCompactSupport h.2.1,
    h₁.continuous.memLp_of_hasCompactSupport h.2.1.deriv,
    (h₁.continuous_deriv le_rfl).memLp_of_hasCompactSupport h.2.1.deriv.deriv⟩

private theorem memLp_time {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 dt) :
    MemLp (fun t : Time => ψ (t : ℝ)) 2 τ := by
  have hp : MeasurePreserving (Subtype.val : Time → ℝ) τ dtTail :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe isOpen_Ioi.measurableSet dt⟩
  exact (hψ.restrict tail).comp_measurePreserving hp

private theorem interval_reads_tail {l r : ℝ} (hl : 1 < l) (hlr : l < r)
    (f ψ : ℝ → ℝ) (hS : tsupport ψ ⊆ Ioo l r) :
    (∫ t : Time, f t.val * ψ t.val ∂τ) = ∫ t in l..r, f t * ψ t := by
  rw [integral_subtype_comap isOpen_Ioi.measurableSet (fun t => f t * ψ t),
    intervalIntegral.integral_of_le hlr.le]
  have hZero {s : Set ℝ} (hs : Ioo l r ⊆ s) :
      (∫ t in s, f t * ψ t) = ∫ t, f t * ψ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      have hz : ψ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hs (hS h)))
      rw [hz,mul_zero])
  exact (hZero (fun _ ht => hl.trans ht.1)).trans (hZero Ioo_subset_Ioc_self).symm

private theorem one_ibp {l r : ℝ} (hl : 1 < l) (hlr : l < r)
    {f f₁ ψ : ℝ → ℝ}
    (hf : ∀ t ∈ tail, HasDerivAt f (f₁ t) t) (hf₁ : ContinuousOn f₁ tail)
    (hψ : ContDiff ℝ 1 ψ) (hSupp : tsupport ψ ⊆ Ioo l r) :
    (∫ t : Time, f₁ t.val * ψ t.val ∂τ) = -(∫ t : Time, f t.val * deriv ψ t.val ∂τ) := by
  have hB : uIcc l r ⊆ tail := by
    rw [uIcc_of_le hlr.le]
    exact fun _ ht => hl.trans_le ht.1
  have h₁ : IntervalIntegrable f₁ dt l r := (hf₁.mono hB).intervalIntegrable
  have h₂ : IntervalIntegrable (deriv ψ) dt l r := (hψ.continuous_deriv le_rfl).intervalIntegrable _ _
  have hD : ∀ t ∈ uIcc l r, HasDerivAt ψ (deriv ψ t) t :=
    fun t _ => (hψ.differentiable one_ne_zero t).hasDerivAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t ht => hf t (hB ht)) hD h₁ h₂
  have hL : ψ l = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hSupp h).1.false)
  have hR : ψ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hSupp h).2.false)
  rw [hL,hR,mul_zero,mul_zero,sub_self,zero_sub] at he
  rw [interval_reads_tail hl hlr f₁ ψ hSupp,
    interval_reads_tail hl hlr f (deriv ψ) (tsupport_deriv_subset.trans hSupp)]
  linarith only [he]

private theorem time_ibp {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : C →L[ℝ] ℝ) {f : ℝ → C} (hf : ∀ t ∈ tail, ContDiffAt ℝ 2 f t)
    {ψ : ℝ → ℝ} (hψ : timeTest ψ) :
    (∫ t : Time, L (deriv f t.val) * ψ t.val ∂τ) =
      -(∫ t : Time, L (f t.val) * deriv ψ t.val ∂τ) ∧
    (∫ t : Time, L (deriv (deriv f) t.val) * ψ t.val ∂τ) =
      (∫ t : Time, L (f t.val) * deriv (deriv ψ) t.val ∂τ) := by
  obtain ⟨l,r,hl,hlr,hSupp⟩ := inner_time_interval hψ.2.1 hψ.2.2
  have hfOn : ContDiffOn ℝ 2 f tail := fun t ht => (hf t ht).contDiffWithinAt
  have hfOn' : ContDiffOn ℝ (1+1) f tail := by convert hfOn using 1; norm_num
  have hf₁ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mp hfOn').2.2
  have hd₁ (t : ℝ) (ht : t ∈ tail) :
      HasDerivAt (fun s => L (f s)) (L (deriv f t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (((hf t ht).differentiableAt (by norm_num)).hasDerivAt)
  have hd₂ (t : ℝ) (ht : t ∈ tail) :
      HasDerivAt (fun s => L (deriv f s)) (L (deriv (deriv f) t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t
      (((hf₁.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt)
  have hC₁ : ContinuousOn (fun t => L (deriv f t)) tail := L.continuous.comp_continuousOn hf₁.continuousOn
  have hC₂ : ContinuousOn (fun t => L (deriv (deriv f) t)) tail :=
    L.continuous.comp_continuousOn (hf₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  have hT := first_test hψ.1
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.1.of_le (by norm_num)
  have hOne := one_ibp hl hlr hd₁ hC₁ hψ₁ hSupp
  have hTwo := one_ibp hl hlr hd₂ hC₂ hψ₁ hSupp
  have hAlt := one_ibp hl hlr hd₁ hC₁ hT (tsupport_deriv_subset.trans hSupp)
  exact ⟨hOne,hTwo.trans (by rw [hAlt,neg_neg])⟩

run_cmd recordBoundary "LOCAL_TIME_INTERVAL_INTEGRATION_BY_PARTS_WITH_BOTH_EXACT_SIGNS"


private theorem actual_cylinder_ae_slices
    {P B T : Type*} [MeasurableSpace P] [MeasurableSpace B] [MeasurableSpace T]
    (μ : Measure P) (ρ : Measure B) (ν : Measure T) [SFinite ρ] [SFinite ν]
    {s : Set P} (hs : MeasurableSet s) (c : B × T → s) (hc : Measurable c)
    (hPush : Measure.map (fun z => (c z).val) (ρ.prod ν) = μ.restrict s)
    {Q : s → Prop}
    (hQ : ∀ᵐ p : s ∂Measure.comap (Subtype.val : s → P) μ, Q p) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂ρ, Q (c (y,t)) := by
  have hMap : Measure.map c (ρ.prod ν) = Measure.comap (Subtype.val : s → P) μ := by
    apply (MeasurableEmbedding.subtype_coe hs).map_injective
    rw [Measure.map_map measurable_subtype_coe hc,map_comap_subtype_coe hs]
    exact hPush
  have hProd : ∀ᵐ z ∂ρ.prod ν, Q (c z) :=
    (MeasurePreserving.mk hc hMap).quasiMeasurePreserving.ae hQ
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).quasiMeasurePreserving.ae hProd)

private theorem product_pair_integrable {Y C : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (m : Measure Y) [SFinite m] (ρ : Lp C 2 m) {F : Y × Time → C}
    (hF : MemLp F 2 (m.prod τ)) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 dt) :
    Integrable (fun z : Y × Time => inner ℝ (ρ z.1) (F z) * ψ z.2.val) (m.prod τ) := by
  let : SigmaFinite τ := time_sigmaFinite
  have hρ := Lp.memLp ρ
  have hψT := memLp_time hψ
  have hmρ : AEStronglyMeasurable (fun z : Y × Time => ρ z.1) (m.prod τ) :=
    hρ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmψ : AEStronglyMeasurable (fun z : Y × Time => ψ z.2.val) (m.prod τ) :=
    hψT.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hTensor : MemLp (fun z : Y × Time => ‖ρ z.1‖ * ‖ψ z.2.val‖) 2 (m.prod τ) := by
    apply (memLp_two_iff_integrable_sq (hmρ.norm.mul hmψ.norm)).2
    simpa only [Pi.mul_apply,mul_pow] using (hρ.norm.integrable_sq.mul_prod hψT.norm.integrable_sq)
  have hMaj : Integrable (fun z : Y × Time => ‖F z‖ * (‖ρ z.1‖ * ‖ψ z.2.val‖)) (m.prod τ) :=
    memLp_one_iff_integrable.mp (hF.norm.fun_mul (r := 1) hTensor)
  refine hMaj.mono' ((hmρ.inner hF.aestronglyMeasurable).mul hmψ) (Eventually.of_forall fun z => ?_)
  calc
    _ = |inner ℝ (ρ z.1) (F z)| * ‖ψ z.2.val‖ := by rw [norm_mul,Real.norm_eq_abs]
    _ ≤ (‖ρ z.1‖ * ‖F z‖) * ‖ψ z.2.val‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

private abbrev timeMoment {Y C : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (m : Measure Y) (ρ : Lp C 2 m) (F : Y × Time → C) (ψ : ℝ → ℝ) : ℝ :=
  ∫ t : Time, (∫ y : Y, inner ℝ (ρ y) (F (y,t)) ∂m) * ψ t.val ∂τ

private theorem timeMoment_integrable {Y C : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (m : Measure Y) [SFinite m] (ρ : Lp C 2 m) {F : Y × Time → C}
    (hF : MemLp F 2 (m.prod τ)) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 dt) :
    Integrable (fun t : Time => (∫ y : Y, inner ℝ (ρ y) (F (y,t)) ∂m) * ψ t.val) τ := by
  let : SigmaFinite τ := time_sigmaFinite
  have h := (product_pair_integrable m ρ hF hψ).integral_prod_right
  simpa only [integral_mul_const] using h

private theorem timeMoment_fubini {Y C : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (m : Measure Y) [SFinite m] (ρ : Lp C 2 m) {F : Y × Time → C}
    (hF : MemLp F 2 (m.prod τ)) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 dt) :
    timeMoment m ρ F ψ = ∫ y : Y, ∫ t : Time, inner ℝ (ρ y) (F (y,t)) * ψ t.val ∂τ ∂m := by
  let : SigmaFinite τ := time_sigmaFinite
  unfold timeMoment
  simp only [← integral_mul_const]
  exact (integral_integral_swap (product_pair_integrable m ρ hF hψ)).symm

private abbrev profile {Y C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (F : Y → ℝ → C) (k : Fin 3) (z : Y × Time) : C :=
  if k.val = 0 then F z.1 z.2.val else if k.val = 1 then deriv (F z.1) z.2.val else
    deriv (deriv (F z.1)) z.2.val

private theorem fubini_ibp {Y C : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (m : Measure Y) [SFinite m] (ρ : Lp C 2 m) {F : Y → ℝ → C}
    (hF : ∀ y t, t ∈ tail → ContDiffAt ℝ 2 (F y) t)
    (hLp : ∀ k : Fin 3, MemLp (profile F k) 2 (m.prod τ))
    {ψ : ℝ → ℝ} (hψ : timeTest ψ) :
    timeMoment m ρ (profile F 1) ψ = -(timeMoment m ρ (profile F 0) (deriv ψ)) ∧
    timeMoment m ρ (profile F 2) ψ = timeMoment m ρ (profile F 0) (deriv (deriv ψ)) := by
  obtain ⟨h0,h1,h2⟩ := time_test_L2 hψ
  rw [timeMoment_fubini m ρ (hLp 1) h0,timeMoment_fubini m ρ (hLp 0) h1,
    timeMoment_fubini m ρ (hLp 2) h0,timeMoment_fubini m ρ (hLp 0) h2,← integral_neg]
  constructor
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => (time_ibp (innerSL ℝ (ρ y)) (hF y) hψ).1
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => (time_ibp (innerSL ℝ (ρ y)) (hF y) hψ).2

run_cmd recordBoundary "JOINT_L2_PRODUCT_TEST_HOLDER_AND_FUBINI_WITHOUT_INDIVIDUAL_UNIFORM_BOUNDS"


private def part (imag : Bool) : ℂ →L[ℝ] ℝ :=
  if imag then Complex.imCLM else Complex.reCLM

private theorem part_ofReal_mul (imag : Bool) (z : ℂ) (r : ℝ) :
    part imag (z * (r : ℂ)) = part imag z * r := by
  cases imag <;> simp [part,Complex.mul_re,Complex.mul_im]

private def vectorOfPart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (imag : Bool) : V :=
  if imag then (Complex.I : ℂ) • eb j else eb j

private theorem part_coordinate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (imag : Bool) (x : V) :
    part imag (eb.repr x j) = (inner ℂ (vectorOfPart eb j imag) x).re := by
  rw [eb.repr_apply_apply]
  cases imag
  · rfl
  · simp [part,vectorOfPart,inner_smul_left,Complex.mul_re]

private theorem read_inner {Y C V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : Measure Y) (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 m × Lp C 2 m)) (v x : V) :
    (inner ℂ v x).re =
      (∫ y, inner ℝ ((WithLp.ofLp (read v)).1 y) ((WithLp.ofLp (read x)).1 y) ∂m) +
      (∫ y, inner ℝ ((WithLp.ofLp (read v)).2 y) ((WithLp.ofLp (read x)).2 y) ∂m) := by
  let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have h := (read.inner_map_map v x).symm
  rw [WithLp.prod_inner_apply] at h
  change (inner ℂ v x).re =
    inner ℝ (WithLp.ofLp (read v)).1 (WithLp.ofLp (read x)).1 +
    inner ℝ (WithLp.ofLp (read v)).2 (WithLp.ofLp (read x)).2 at h
  simpa only [L2.inner_def] using h

private abbrev modeOf {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (g : ℝ → V) (t : ℝ) : ℂ := eb.repr (g t) j

private abbrev timePair (z : ℝ → ℂ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ t : ℝ, z t * (ψ t : ℂ) ∂dt

private theorem timePair_part {Y C V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : Measure Y) [SFinite m] (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 m × Lp C 2 m))
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (imag : Bool)
    {g : Lp V 2 dtTail} {z : Lp V 2 dt}
    (hz : (fun t => z t) =ᵐ[dt] tail.indicator (fun t => g t))
    {F G : Y × Time → C} (hF : MemLp F 2 (m.prod τ)) (hG : MemLp G 2 (m.prod τ))
    (hRead : ∀ᵐ t : Time ∂τ, ∀ᵐ y : Y ∂m,
      let p := WithLp.ofLp (read (g t.val));
      p.1 y = F (y,t) ∧ p.2 y = G (y,t))
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 dt)
    (hInt : Integrable (fun t => modeOf eb j z t * (ψ t : ℂ)) dt) :
    let ρ := WithLp.ofLp (read (vectorOfPart eb j imag));
    part imag (timePair (modeOf eb j z) ψ) =
      timeMoment m ρ.1 F ψ + timeMoment m ρ.2 G ψ := by
  intro ρ
  have hLocal : (fun t => part imag (modeOf eb j z t * (ψ t : ℂ))) =ᵐ[dt]
      tail.indicator (fun t => part imag (modeOf eb j g t) * ψ t) := by
    filter_upwards [hz] with t ht
    rw [part_ofReal_mul]
    by_cases h : t ∈ tail
    · have he : z t = g t := ht.trans (indicator_of_mem h _)
      rw [indicator_of_mem h,show modeOf eb j z t = modeOf eb j g t from congrArg (fun x => eb.repr x j) he]
    · have he : z t = 0 := ht.trans (indicator_of_notMem h _)
      rw [indicator_of_notMem h]
      simp [modeOf,he]
  have hAngular : ∀ᵐ t : Time ∂τ,
      part imag (modeOf eb j g t.val) =
        (∫ y, inner ℝ (ρ.1 y) (F (y,t)) ∂m) + (∫ y, inner ℝ (ρ.2 y) (G (y,t)) ∂m) := by
    filter_upwards [hRead] with t ht
    rw [part_coordinate]
    refine (read_inner m read (vectorOfPart eb j imag) (g t.val)).trans (congrArg₂ (· + ·) ?_ ?_)
    · apply integral_congr_ae
      exact ht.mono (fun y hy => congrArg (fun w => inner ℝ (ρ.1 y) w) hy.1)
    · apply integral_congr_ae
      exact ht.mono (fun y hy => congrArg (fun w => inner ℝ (ρ.2 y) w) hy.2)
  unfold timePair
  rw [← (part imag).integral_comp_comm hInt,integral_congr_ae hLocal,integral_indicator isOpen_Ioi.measurableSet,
    ← integral_subtype_comap isOpen_Ioi.measurableSet]
  have he : (fun t : Time => part imag (modeOf eb j g t.val) * ψ t.val) =ᵐ[τ]
      (fun t : Time => (∫ y, inner ℝ (ρ.1 y) (F (y,t)) ∂m) * ψ t.val) +
      (fun t : Time => (∫ y, inner ℝ (ρ.2 y) (G (y,t)) ∂m) * ψ t.val) := by
    filter_upwards [hAngular] with t ht
    rw [ht,add_mul]
    rfl
  exact (integral_congr_ae he).trans
    (integral_add (timeMoment_integrable m ρ.1 hF hψ) (timeMoment_integrable m ρ.2 hG hψ))

run_cmd recordBoundary "REAL_AND_IMAGINARY_HILBERT_COORDINATES_ARE_THE_SAME_ACTUAL_ANGULAR_PAIRINGS"


private theorem eq_of_parts {z w : ℂ} (h : ∀ imag, part imag z = part imag w) : z = w :=
  Complex.ext (h false) (h true)

private theorem modal_ibp {Y C V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : Measure Y) [SFinite m] (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 m × Lp C 2 m))
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ)
    (g : Fin 3 → Lp V 2 dtTail) (z : Fin 3 → Lp V 2 dt)
    (hZero : ∀ k : Fin 3, (fun t => z k t) =ᵐ[dt] tail.indicator (fun t => g k t))
    (F G : Y → ℝ → C)
    (hF : ∀ y t, t ∈ tail → ContDiffAt ℝ 2 (F y) t)
    (hG : ∀ y t, t ∈ tail → ContDiffAt ℝ 2 (G y) t)
    (hLpF : ∀ k : Fin 3, MemLp (profile F k) 2 (m.prod τ))
    (hLpG : ∀ k : Fin 3, MemLp (profile G k) 2 (m.prod τ))
    (hRead : ∀ k : Fin 3, ∀ᵐ t : Time ∂τ, ∀ᵐ y : Y ∂m,
      let p := WithLp.ofLp (read (g k t.val));
      p.1 y = profile F k (y,t) ∧ p.2 y = profile G k (y,t))
    (hInt : ∀ (k : Fin 3) (ψ : ℝ → ℝ), MemLp ψ 2 dt →
      Integrable (fun t => modeOf eb j (z k) t * (ψ t : ℂ)) dt)
    (ψ : ℝ → ℝ) (hψ : timeTest ψ) :
    timePair (modeOf eb j (z 1)) ψ = -(timePair (modeOf eb j (z 0)) (deriv ψ)) ∧
    timePair (modeOf eb j (z 2)) ψ = timePair (modeOf eb j (z 0)) (deriv (deriv ψ)) := by
  obtain ⟨hψ0,hψ1,hψ2⟩ := time_test_L2 hψ
  have hPart (imag : Bool) (k : Fin 3) (φ : ℝ → ℝ) (hφ : MemLp φ 2 dt) :
      let ρ := WithLp.ofLp (read (vectorOfPart eb j imag));
      part imag (timePair (modeOf eb j (z k)) φ) =
        timeMoment m ρ.1 (profile F k) φ + timeMoment m ρ.2 (profile G k) φ :=
    timePair_part m read eb j imag (hZero k) (hLpF k) (hLpG k) (hRead k) hφ (hInt k φ hφ)
  constructor
  · apply eq_of_parts
    intro imag
    let ρ := WithLp.ofLp (read (vectorOfPart eb j imag))
    have hF' := (fubini_ibp m ρ.1 hF hLpF hψ).1
    have hG' := (fubini_ibp m ρ.2 hG hLpG hψ).1
    rw [map_neg,hPart imag 1 ψ hψ0,hPart imag 0 (deriv ψ) hψ1]
    change timeMoment m ρ.1 (profile F 1) ψ + timeMoment m ρ.2 (profile G 1) ψ = _
    rw [hF',hG',neg_add]
  · apply eq_of_parts
    intro imag
    let ρ := WithLp.ofLp (read (vectorOfPart eb j imag))
    have hF' := (fubini_ibp m ρ.1 hF hLpF hψ).2
    have hG' := (fubini_ibp m ρ.2 hG hLpG hψ).2
    rw [hPart imag 2 ψ hψ0,hPart imag 0 (deriv (deriv ψ)) hψ2]
    exact congrArg₂ (· + ·) hF' hG'

private def modeVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) : V →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp eb.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

private theorem zero_eigen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ)
    {gS g₀ : Lp V 2 dtTail} {zS z₀ : Lp V 2 dt} (eigenvalue : ℂ)
    (hS : (fun t => zS t) =ᵐ[dt] tail.indicator (fun t => gS t))
    (h₀ : (fun t => z₀ t) =ᵐ[dt] tail.indicator (fun t => g₀ t))
    (hEigen : ∀ᵐ t ∂dtTail, modeOf eb j gS t = eigenvalue * modeOf eb j g₀ t) :
    ∀ᵐ t ∂dt, modeOf eb j zS t = eigenvalue * modeOf eb j z₀ t := by
  filter_upwards [(ae_restrict_iff' isOpen_Ioi.measurableSet).1 hEigen,hS,h₀] with t he hs h0
  by_cases ht : t ∈ tail
  · have hSt : zS t = gS t := hs.trans (indicator_of_mem ht _)
    have h₀t : z₀ t = g₀ t := h0.trans (indicator_of_mem ht _)
    simpa only [modeOf,hSt,h₀t] using he ht
  · have hSt : zS t = 0 := hs.trans (indicator_of_notMem ht _)
    have h₀t : z₀ t = 0 := h0.trans (indicator_of_notMem ht _)
    simp [modeOf,hSt,h₀t]

private theorem mode_substitution {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : D →ₗ[ℝ] Lp V 2 dtTail) (Z : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt)
    (hZ : ∀ g : Lp V 2 dtTail, (fun t => Z g t) =ᵐ[dt] tail.indicator (fun t => g t))
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (a : Fin 3 → D) (aS : D) (eigenvalue : ℂ) (κ : ℝ)
    (hEigen : ∀ᵐ t ∂dtTail, modeOf eb j (U aS) t = eigenvalue * modeOf eb j (U (a 0)) t) :
    ∀ᵐ t ∂dt,
      modeOf eb j (Z (U (aS-a 2-(2*κ) • a 1-κ^2 • a 0))) t =
        (eigenvalue-(κ : ℂ)^2) * modeOf eb j (Z (U (a 0))) t -
          modeOf eb j (Z (U (a 2))) t - (2*(κ : ℂ)) * modeOf eb j (Z (U (a 1))) t := by
  let T : D →ₗ[ℝ] Lp V 2 dt := (Z.toLinearMap.restrictScalars ℝ).comp U
  have hAE : (fun t => T (aS-a 2-(2*κ) • a 1-κ^2 • a 0) t) =ᵐ[dt]
      (fun t => T aS t - T (a 2) t - (2*κ) • T (a 1) t - κ^2 • T (a 0) t) := by
    simp only [map_sub,map_smul]
    exact (Lp.coeFn_sub _ _).trans
      (((Lp.coeFn_sub _ _).trans ((Lp.coeFn_sub _ _).sub (Lp.coeFn_smul _ _))).sub (Lp.coeFn_smul _ _))
  have hEigen' := zero_eigen eb j eigenvalue (hZ (U aS)) (hZ (U (a 0))) hEigen
  filter_upwards [hAE,hEigen'] with t ht he
  change modeVec eb j (T (aS-a 2-(2*κ) • a 1-κ^2 • a 0) t) =
    (eigenvalue-(κ : ℂ)^2) * modeVec eb j (T (a 0) t) - modeVec eb j (T (a 2) t) -
      (2*(κ : ℂ)) * modeVec eb j (T (a 1) t)
  change modeVec eb j (T aS t) = eigenvalue * modeVec eb j (T (a 0) t) at he
  rw [ht,map_sub,map_sub,map_sub,map_smul,map_smul,he]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

private theorem same_rhs
    {x₀ x₁ x₂ xOut : ℝ → ℂ} {ψ : ℝ → ℝ} (c k : ℂ)
    (hOut : ∀ᵐ t ∂dt, xOut t = c*x₀ t-x₂ t-k*x₁ t)
    (hI₀ : Integrable (fun t => x₀ t * (ψ t : ℂ)) dt)
    (hI₁ : Integrable (fun t => x₁ t * (ψ t : ℂ)) dt)
    (hI₂ : Integrable (fun t => x₂ t * (ψ t : ℂ)) dt)
    (hD₁ : Integrable (fun t => x₀ t * ((deriv ψ t : ℝ) : ℂ)) dt)
    (hD₂ : Integrable (fun t => x₀ t * ((deriv (deriv ψ) t : ℝ) : ℂ)) dt)
    (h₁ : timePair x₁ ψ = -(timePair x₀ (deriv ψ)))
    (h₂ : timePair x₂ ψ = timePair x₀ (deriv (deriv ψ))) :
    timePair xOut ψ = ∫ t, x₀ t * (c*(ψ t : ℂ)-((deriv (deriv ψ) t : ℝ) : ℂ)+k*((deriv ψ t : ℝ) : ℂ)) ∂dt := by
  let f₀ (t : ℝ) := x₀ t * (ψ t : ℂ)
  let f₁ (t : ℝ) := x₁ t * (ψ t : ℂ)
  let f₂ (t : ℝ) := x₂ t * (ψ t : ℂ)
  let d₁ (t : ℝ) := x₀ t * ((deriv ψ t : ℝ) : ℂ)
  let d₂ (t : ℝ) := x₀ t * ((deriv (deriv ψ) t : ℝ) : ℂ)
  have hL : timePair xOut ψ = ∫ t, c*f₀ t-f₂ t-k*f₁ t ∂dt :=
    integral_congr_ae (hOut.mono (fun t ht => by
      change xOut t * (ψ t : ℂ) = c*f₀ t-f₂ t-k*f₁ t
      rw [ht]
      dsimp only [f₀,f₁,f₂]
      ring))
  have hR :
      (∫ t, x₀ t * (c*(ψ t : ℂ)-((deriv (deriv ψ) t : ℝ) : ℂ)+k*((deriv ψ t : ℝ) : ℂ)) ∂dt) =
        ∫ t, c*f₀ t-d₂ t+k*d₁ t ∂dt :=
    integral_congr_ae (Eventually.of_forall (fun t => by dsimp [f₀,d₂,d₁]; ring))
  have hLL := integral_sub ((hI₀.const_mul c).sub hI₂) (hI₁.const_mul k)
  have hRR := integral_add ((hI₀.const_mul c).sub hD₂) (hD₁.const_mul k)
  rw [hL,hR,show (∫ t, c*f₀ t-f₂ t-k*f₁ t ∂dt) =
    (∫ t, c*f₀ t-f₂ t ∂dt) - (∫ t, k*f₁ t ∂dt) from hLL,
    show (∫ t, c*f₀ t-d₂ t+k*d₁ t ∂dt) =
    (∫ t, c*f₀ t-d₂ t ∂dt) + (∫ t, k*d₁ t ∂dt) from hRR]
  rw [show (∫ t, c*f₀ t-f₂ t ∂dt) = (∫ t, c*f₀ t ∂dt)-(∫ t, f₂ t ∂dt)
    from integral_sub (hI₀.const_mul c) hI₂,
    show (∫ t, c*f₀ t-d₂ t ∂dt) = (∫ t, c*f₀ t ∂dt)-(∫ t, d₂ t ∂dt)
    from integral_sub (hI₀.const_mul c) hD₂]
  simp only [integral_const_mul]
  change c * timePair x₀ ψ - timePair x₂ ψ - k * timePair x₁ ψ =
    c * timePair x₀ ψ - timePair x₀ (deriv (deriv ψ)) + k * timePair x₀ (deriv ψ)
  rw [h₁,h₂]
  ring

run_cmd recordBoundary "ORIGINAL_DRIFT_SIGN_AND_THE_SAME_COORDINATE_ZERO_EXTENSION"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_mode_graph_accepts_the_profile_from_fubini_time_integration :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t)) ∧
          let mode := fun (e : Bool) (j : ℕ) (a : Input e) (t : ℝ) =>
            (eb.repr (zeroExtend (U e a) t)) j;
          ∃ pair : ∀ (e : Bool), ℕ → (ℝ → ℂ) → Input e →L[ℝ] ℂ,
            (∀ (e : Bool) (j : ℕ) (η : ℝ → ℂ), MemLp η 2 dt →
              ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
              ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
                pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt) ∧
            ∀ (e weighted : Bool),
              let κ : ℝ := if weighted && !e then -S.delta false else 0;
              let Test := fun ψ : ℝ → ℝ =>
                ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
              let asC := fun (ψ : ℝ → ℝ) (t : ℝ) => (ψ t : ℂ);
              let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                ((freq e j : ℂ)^2 - (κ : ℂ)^2) * asC ψ t -
                  ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
              ∃ W : Submodule ℝ (Input e × Input e),
                (W : Set (Input e × Input e)) =
                  {a | ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                    (∫ t : ℝ, mode e j a.2 t * asC ψ t ∂dt) =
                      (∫ t : ℝ, mode e j a.1 t * rhs j ψ t ∂dt)} ∧
                IsClosed (W : Set (Input e × Input e)) ∧ CompleteSpace W ∧
                (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                  MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt ∧
                  ∀ a : Input e × Input e,
                    Integrable (fun t => mode e j a.2 t * asC ψ t) dt ∧
                    Integrable (fun t => mode e j a.1 t * rhs j ψ t) dt) ∧
                (∀ (aN : ℕ → Input e × Input e) (a : Input e × Input e),
                  Tendsto aN atTop (𝓝 a) → (∀ n, aN n ∈ W) → a ∈ W) ∧
                ∀ (a : Fin 3 → Input e) (aS : Input e) (F G₀ : E e → ℝ → Color),
                  (∀ y t, t ∈ timeSet →
                    ContDiffAt ℝ 2 (F y) t ∧ ContDiffAt ℝ 2 (G₀ y) t) →
                  let profile := fun (f : E e → ℝ → Color) (k : Fin 3) (y : E e) (t : ℝ) =>
                    if k.val = 0 then f y t else if k.val = 1 then deriv (f y) t else
                      deriv (deriv (f y)) t;
                  (∀ k : Fin 3,
                    MemLp (fun z : Cyl e => profile F k z.1 z.2.val) 2 (cylVol e) ∧
                    MemLp (fun z : Cyl e => profile G₀ k z.1 z.2.val) 2 (cylVol e)) →
                  (∀ k : Fin 3, ∀ᵐ q : (region e : Set P) ∂physVol e,
                    let z := (cyl e).symm q;
                    (a k).fst q = profile F k z.1 z.2.val ∧
                    (a k).snd q = profile G₀ k z.1 z.2.val) →
                  (∀ j : ℕ, ∀ᵐ t ∂dtTail,
                    (eb.repr (U e aS t)) j =
                      (freq e j : ℂ)^2 * (eb.repr (U e (a 0) t)) j) →
                  let aOut := aS - a 2 - (2 * κ) • a 1 - κ^2 • a 0;
                  (a 0,aOut) ∈ W ∧
                  ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                    (∫ t : ℝ, mode e j (a 1) t * asC ψ t ∂dt) =
                      -(∫ t : ℝ, mode e j (a 0) t * asC (deriv ψ) t ∂dt) ∧
                    (∫ t : ℝ, mode e j (a 2) t * asC ψ t ∂dt) =
                      (∫ t : ℝ, mode e j (a 0) t * asC (deriv (deriv ψ)) t ∂dt)

:= by
  intro K disk ν omega S G P timeSet Tm E Cyl baseVol timeVol cylVol endMap Color EndR
    dt dtTail hGeom region readTime hOpen hRegion hTime physVol Input V vNorm vInner vComplete
    readScalar hI eb freq
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  obtain ⟨cyl,hPoint,hRead,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,hGraph⟩ :=
    OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead.same_original_physical_end_modes_define_a_closed_weak_normal_graph
      S hGeom region readTime hOpen hRegion hTime V readScalar hI eb freq
  run_tac liftM (recordBoundary "ORIGINAL_CYLINDER_COMPLEXIFICATION_AND_GRAPH_CHOSEN_ONCE")
  refine ⟨cyl,hPoint,hRead,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,?_⟩
  intro e weighted κ Test asC rhs
  obtain ⟨W,hW,hClosed,hComplete,hTests,hLimit⟩ := hGraph e weighted
  refine ⟨W,hW,hClosed,hComplete,hTests,hLimit,?_⟩
  intro a aS F G₀ hSmooth jet hLp hPhysical hEigen aOut
  let : SigmaFinite timeVol := time_sigmaFinite
  let : SigmaFinite (baseVol e) :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_sigmaFinite
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  have hValue (k : Fin 3) : ∀ᵐ t : Tm ∂timeVol, ∀ᵐ y : E e ∂baseVol e,
      let xy := WithLp.ofLp (readScalar e ((U e (a k)) t.val));
      xy.1 y = jet F k y t.val ∧ xy.2 y = jet G₀ k y t.val := by
    have hPhy := actual_cylinder_ae_slices S.measure (baseVol e) timeVol (hOpen e).measurableSet
      (cyl e) (cyl e).continuous.measurable (hMeasure e) (hPhysical k)
    filter_upwards [hPhy,hSlice e (a k)] with t hAt hV
    filter_upwards [hAt,hV] with y hP hR
    change (a k).fst (cyl e (y,t)) = jet F k ((cyl e).symm (cyl e (y,t))).1
      ((cyl e).symm (cyl e (y,t))).2.val ∧
      (a k).snd (cyl e (y,t)) = jet G₀ k ((cyl e).symm (cyl e (y,t))).1
        ((cyl e).symm (cyl e (y,t))).2.val at hP
    rw [Homeomorph.symm_apply_apply] at hP
    exact ⟨hR.1.trans hP.1,hR.2.trans hP.2⟩
  run_tac liftM (recordBoundary "THREE_ORIGINAL_PHYSICAL_COLOR_READS_TRANSFERRED_TO_ACTUAL_TIME_SLICES")
  let m (j : ℕ) (a₀ : Input e) (t : ℝ) := (eb.repr (zeroExtend (U e a₀) t)) j
  have hInt (j : ℕ) (a₀ : Input e) (ψ : ℝ → ℝ) (hψ : MemLp ψ 2 dt) :
      Integrable (fun t => m j a₀ t * (ψ t : ℂ)) dt :=
    ((hPair e j (fun t => (ψ t : ℂ)) (Complex.ofRealCLM.comp_memLp' hψ)).2 a₀).1
  have hIBP (j : ℕ) (ψ : ℝ → ℝ) (hψ : Test ψ) :
      timePair (m j (a 1)) ψ = -(timePair (m j (a 0)) (deriv ψ)) ∧
      timePair (m j (a 2)) ψ = timePair (m j (a 0)) (deriv (deriv ψ)) :=
    modal_ibp (baseVol e) (readScalar e) eb j
      (fun k => U e (a k)) (fun k => zeroExtend (U e (a k))) (fun k => hZero (U e (a k))) F G₀
      (fun y t ht => (hSmooth y t ht).1) (fun y t ht => (hSmooth y t ht).2)
      (fun k => (hLp k).1) (fun k => (hLp k).2) hValue
      (fun k φ hφ => hInt j (a k) φ hφ) ψ hψ
  run_tac liftM (recordBoundary "FUBINI_PROVES_THE_FIRST_AND_SECOND_IDENTITIES_FOR_THE_LITERAL_MODE_VALUES")
  refine ⟨?_,hIBP⟩
  rw [← SetLike.mem_coe,hW]
  intro j ψ hψ
  have hOut := mode_substitution (U e).toLinearEquiv.toLinearMap zeroExtend hZero eb j a aS
    ((freq e j : ℂ)^2) κ (hEigen j)
  obtain ⟨hψ0,hψ1,hψ2⟩ := time_test_L2 hψ
  exact same_rhs (((freq e j : ℂ)^2)-(κ : ℂ)^2) (2*(κ : ℂ)) hOut
    (hInt j (a 0) ψ hψ0) (hInt j (a 1) ψ hψ0) (hInt j (a 2) ψ hψ0)
    (hInt j (a 0) (deriv ψ) hψ1) (hInt j (a 0) (deriv (deriv ψ)) hψ2)
    (hIBP j ψ hψ).1 (hIBP j ψ hψ).2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph
