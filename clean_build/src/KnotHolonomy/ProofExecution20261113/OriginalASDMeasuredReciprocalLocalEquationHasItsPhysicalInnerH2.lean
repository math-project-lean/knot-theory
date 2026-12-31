import KnotHolonomy.ProofExecution20261113.OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1381:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5d61c023775b_B1381_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Mode := Fin 4 → ℤ
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev vol := (volume : Measure E4)
private abbrev HL (r : ℕ) := Lp (Color r) 2 haar
private abbrev floorLp (r : ℕ) (V : Set E4) := Lp (Color r) 2 (vol.restrict V)
private abbrev box : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev closedBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}
private abbrev lattice (k : Mode) : E4 := WithLp.toLp 2 (fun i => (2 * Real.pi) * (k i : ℝ))
private abbrev physRead (z : Torus) : E4 :=
  WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev sat (U : Set E4) : Set E4 := {x | ∃ n : Mode, x + lattice n ∈ U}
private abbrev mass : ℝ := ((2 * Real.pi)^4)⁻¹
private abbrev part {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 4) (v : E4 → F) (x : E4) :=
  fderiv ℝ v x (EuclideanSpace.single i 1)
private abbrev Periodic {F : Type} (v : E4 → F) := ∀ (n : Mode) x, v (x+lattice n) = v x
private abbrev Test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Set E4) (v : E4 → F) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ V
private abbrev Germ {F : Type} (f g : E4 → F) :=
  ∃ O : Set E4, IsOpen O ∧ closedBox ⊆ O ∧ EqOn f g O
private abbrev localOp {r : ℕ} (gram : E4 → Mat4) (b : Fin 4 → E4 → EndColor r)
    (c : E4 → EndColor r) (v : E4 → Color r) (x : E4) : Color r :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((gram x)⁻¹ i j) • part i (part j v) x) +
    (∑ i : Fin 4, b i x (part i v x)) + c x (v x)
private abbrev periodicOp {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r)
    (v : E4 → Color r) (x : E4) : Color r :=
  -(∑ i : Fin 4, part i (part i v) x) +
    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • part i (part j v) x) +
    (∑ i : Fin 4, b i x (part i v x)) + c x (v x)

open Lean Elab Term in
elab "pinned1381% " mod:ident nm:ident : term => do
  let moduleName := Name.str (Name.str (Name.str .anonymous "KnotHolonomy") "ProofExecution20261113")
    (mod.getId.toString)
  let name := mkPrivateNameCore moduleName (moduleName ++ nm.getId)
  let info ← getConstInfo name
  return mkConst name (info.levelParams.map fun _ => .zero)

private theorem part_germ {r : ℕ} {f g : E4 → Color r} {x : E4}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 4) : part i f =ᶠ[𝓝 x] part i g :=
  h.fderiv.fun_comp (fun L => L (EuclideanSpace.single i 1))

private theorem test_vanishes {r : ℕ} {U : Set E4} {v : E4 → Color r}
    (h : tsupport v ⊆ U) {x : E4} (hx : x ∉ U) : v =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun hh => hx (h hh)

private theorem part_zero {r : ℕ} (i : Fin 4) : part i (0 : E4 → Color r) = 0 := by
  funext x
  simp only [part,fderiv_zero,Pi.zero_apply,zero_apply]

private theorem periodic_germ {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r)
    {f g : E4 → Color r} {x : E4} (h : f =ᶠ[𝓝 x] g) :
    periodicOp a b c f x = periodicOp a b c g x := by
  have h₁ (i : Fin 4) := (part_germ h i).eq_of_nhds
  have h₂ (i j : Fin 4) := (part_germ (part_germ h j) i).eq_of_nhds
  simp only [periodicOp,h.eq_of_nhds,h₁,h₂]

private theorem local_op_zero {r : ℕ} (gram : E4 → Mat4) (b : Fin 4 → E4 → EndColor r)
    (c : E4 → EndColor r) {U : Set E4} {v : E4 → Color r} (hv : tsupport v ⊆ U)
    {x : E4} (hx : x ∉ U) : localOp gram b c v x = 0 := by
  have h := test_vanishes hv hx
  have h₀ : v x = 0 := h.eq_of_nhds
  have hd₀ (i : Fin 4) : part i (0 : E4 → Color r) x = 0 := congrFun (part_zero (r := r) i) x
  have h₁ (i : Fin 4) : part i v x = 0 := (part_germ h i).eq_of_nhds.trans (hd₀ i)
  have h₂ (i j : Fin 4) : part i (part j v) x = 0 := by
    calc
      _ = part i (part j (0 : E4 → Color r)) x := (part_germ (part_germ h j) i).eq_of_nhds
      _ = part i (0 : E4 → Color r) x := congrArg (fun f : E4 → Color r => part i f x) (part_zero j)
      _ = 0 := hd₀ i
  simp only [localOp,h₀,h₁,h₂,smul_zero,map_zero,Finset.sum_const_zero,neg_zero,add_zero]

private theorem scalar_plateau (x : E4) (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    ∃ χ : E4 → ℝ, Test (Metric.ball x t) χ ∧ ∀ y ∈ Metric.closedBall x s, χ y = 1 := by
  let bump : ContDiffBump x := ⟨s,(s+t)/2,hs,by linarith⟩
  refine ⟨bump,⟨bump.contDiff,bump.hasCompactSupport,?_⟩,fun y hy => bump.one_of_mem_closedBall hy⟩
  rw [bump.tsupport_eq]
  exact Metric.closedBall_subset_ball (by change (s+t)/2 < t; linarith)

private theorem two_periodic_cutoffs (x : E4) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (ht : Metric.ball x t ⊆ box) :
    ∃ χ η : E4 → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ n y, χ (y+lattice n)=χ y ∧ η (y+lattice n)=η y) ∧
      tsupport χ ⊆ sat (Metric.ball x t) ∧ tsupport η ⊆ interior {y | χ y = 1} ∧
      ∀ y ∈ Metric.ball x s, η y = 1 := by
  let mid := (s+t)/2
  have hsm : s < mid := by dsimp [mid]; linarith
  have hmt : mid < t := by dsimp [mid]; linarith
  have hmid : 0 < mid := hs.trans hsm
  have hmb : Metric.ball x mid ⊆ box := (Metric.ball_subset_ball hmt.le).trans ht
  obtain ⟨χ0,hχ0,hχone⟩ := scalar_plateau x mid t hmid hmt
  obtain ⟨η0,hη0,hηone⟩ := scalar_plateau x s mid hs hsm
  obtain ⟨_,_,_,hOuter,_⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      ℝ (Metric.ball x t) Metric.isOpen_ball ht
  obtain ⟨hMidOpen,_,_,hInner,_⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      ℝ (Metric.ball x mid) Metric.isOpen_ball hmb
  obtain ⟨χ,hχ,hχp,hχs,O,hO,hOBox,hχGerm⟩ := hOuter χ0 hχ0.1 hχ0.2.1 hχ0.2.2
  obtain ⟨η,hη,hηp,hηs,B,hB,hBBox,hηGerm⟩ := hInner η0 hη0.1 hη0.2.1 hη0.2.2
  refine ⟨χ,η,hχ,hη,fun n y => ⟨hχp n y,hηp n y⟩,hχs,?_,?_⟩
  · apply hηs.trans
    apply interior_maximal _ hMidOpen
    rintro y ⟨n,hn⟩
    change χ y = 1
    have hcBox : y + lattice n ∈ closedBox := fun i => ⟨(hmb hn i).1.le,(hmb hn i).2.le⟩
    exact (hχp n y).symm.trans ((hχGerm (hOBox hcBox)).trans (hχone _ (Metric.ball_subset_closedBall hn)))
  · intro y hy
    have hx' : y ∈ Metric.ball x mid := Metric.ball_subset_ball hsm.le hy
    have hyBox : y ∈ closedBox := fun i => ⟨(hmb hx' i).1.le,(hmb hx' i).2.le⟩
    exact (hηGerm (hBBox hyBox)).trans (hηone _ (Metric.ball_subset_closedBall hy))

run_cmd recordBoundary "EXACT_NESTED_PHYSICAL_AND_PERIODIC_PLATEAUS"

private theorem density_conversion {r : ℕ} (Q U : Set E4)
    (hQ : IsCompact Q) (hne : Q.Nonempty) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (ρ : E4 → ℝ) (hρ : ContinuousOn ρ Q) (hPos : ∀ x ∈ Q, 0 < ρ x) :
    let phys := (vol.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x));
    (∀ u : Lp (Color r) 2 phys, MemLp (fun x => ρ x • u x) 2 (vol.restrict U)) ∧
    ∀ (u : Lp (Color r) 2 phys) (p : E4 → Color r),
      (∫ x, inner ℝ (u x) (p x) ∂phys) =
        ∫ x, inner ℝ (ρ x • u x) (p x) ∂(vol.restrict U) := by
  intro phys
  have hMeas : AEMeasurable ρ (vol.restrict U) :=
    (hρ.mono hUQ).aemeasurable hU.measurableSet
  obtain ⟨x,hx,hMin⟩ := hQ.exists_isMinOn hne hρ
  let m := ENNReal.ofReal (ρ x)
  have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.mpr (hPos x hx)).ne'
  have hmT : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLower : m • (vol.restrict U) ≤ phys := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hMin (hUQ hy))
  have hDom : vol.restrict U ≤ m⁻¹ • phys := by
    calc
      _ = m⁻¹ • (m • (vol.restrict U)) := by
        rw [smul_smul,ENNReal.inv_mul_cancel hm0 hmT,one_smul]
      _ ≤ _ := by
        intro s
        simp only [Measure.smul_apply,smul_eq_mul]
        gcongr
        simpa only [Measure.smul_apply,smul_eq_mul] using hLower s
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn hρ
  refine ⟨fun u => ?_,fun u p => ?_⟩
  · have hu : MemLp (fun y => u y) 2 (vol.restrict U) :=
      ((Lp.memLp u).smul_measure (ENNReal.inv_ne_top.mpr hm0)).mono_measure hDom
    apply hu.of_le_mul (c := M) (hMeas.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    change ‖ρ y • u y‖ ≤ M * ‖u y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM y (hUQ hy)) (norm_nonneg _)
  · change (∫ x, inner ℝ (u x) (p x) ∂((vol.restrict U).withDensity fun x => ENNReal.ofReal (ρ x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hMeas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [ENNReal.toReal_ofReal (hPos y (hUQ hy)).le,real_inner_smul_left,smul_eq_mul]

private theorem restrict_pair {r : ℕ} {U V : Set E4} (hUV : U ⊆ V) (hU : MeasurableSet U)
    (f p : E4 → Color r) (hZero : ∀ x ∉ U, p x = 0) :
    (∫ x, inner ℝ (f x) (p x) ∂(vol.restrict V)) = ∫ x, inner ℝ (f x) (p x) ∂(vol.restrict U) := by
  have he : U.indicator (fun x => inner ℝ (f x) (p x)) = fun x => inner ℝ (f x) (p x) := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hZero x hx,inner_zero_right]
  rw [← Measure.restrict_restrict_of_subset hUV,← integral_indicator hU,he]

private theorem mass_pos : 0 < mass :=
  inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)

private theorem haar_read_return {r : ℕ} (Q : Set E4) (hQ : IsCompact Q) (hQbox : Q ⊆ box) :
    MeasurableEmbedding physRead ∧
    MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q) ∧
    ∃ (read : HL r →L[ℝ] floorLp r Q) (ret : floorLp r Q →L[ℝ] HL r),
      (∀ f : floorLp r Q, (fun z => ret f z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f (physRead z))) ∧
      (∀ f : HL r, (fun z => ret (read f) z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f z)) := by
  let idE := ContinuousLinearEquiv.refl ℝ E4
  have hDet : LinearMap.det idE.toLinearEquiv.toLinearMap = 1 := LinearMap.det_id
  have hPos : 0 < |LinearMap.det idE.toLinearEquiv.toLinearMap| := by rw [hDet,abs_one]; exact zero_lt_one
  have hAff : (fun x : E4 => 0 + idE x) = id := funext fun x => zero_add x
  have hVol : Measure.map (fun x : E4 => 0 + idE x) vol =
      ENNReal.ofReal (|LinearMap.det idE.toLinearEquiv.toLinearMap|⁻¹) • vol := by
    rw [hAff,Measure.map_id,hDet,abs_one,inv_one,ENNReal.ofReal_one,one_smul]
  have hMass : ((2 * Real.pi)^4)⁻¹ * |LinearMap.det idE.toLinearEquiv.toLinearMap|⁻¹ = mass := by
    rw [hDet,abs_one,inv_one,mul_one]
  have hHalf : Q ⊆ (fun x : E4 => 0 + idE x) '' {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    exact ⟨x,fun i => ⟨(hQbox hx i).1,(hQbox hx i).2.le⟩,congrFun hAff x⟩
  have hh :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      (Color r) (0 : E4) idE hPos hVol Q hQ hHalf
  simp only [hAff,id_comp,hMass] at hh
  obtain ⟨hEmb,hMap,_,_,read,ret,_,hRet,_,_,_,hRoundtrip,_,_,_⟩ := hh
  exact ⟨hEmb,hMap,read,ret,hRet,hRoundtrip⟩

private theorem return_pair {r : ℕ} {Q : Set E4}
    (hQ : MeasurableSet Q) (hE : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q))
    (u : floorLp r Q) (v : HL r)
    (hRet : (fun z => v z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => u (physRead z)))
    (p : E4 → Color r) :
    (∫ z, inner ℝ (v z) (p (physRead z)) ∂haar) =
      mass * ∫ x, inner ℝ (u x) (p x) ∂(vol.restrict Q) := by
  let Qt := physRead ⁻¹' Q
  have he (z : Torus) :
      inner ℝ (Qt.indicator (fun z => u (physRead z)) z) (p (physRead z)) =
        Qt.indicator (fun z => inner ℝ (u (physRead z)) (p (physRead z))) z := by
    by_cases hz : z ∈ Qt
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz,inner_zero_left]
  calc
    _ = ∫ z, Qt.indicator (fun z => inner ℝ (u (physRead z)) (p (physRead z))) z ∂haar :=
      integral_congr_ae (hRet.mono fun z hz => (congrArg (fun x => inner ℝ x (p (physRead z))) hz).trans (he z))
    _ = ∫ z, inner ℝ (u (physRead z)) (p (physRead z)) ∂(haar.restrict Qt) :=
      integral_indicator (hE.measurable hQ)
    _ = ∫ x, inner ℝ (u x) (p x) ∂(ENNReal.ofReal mass • vol.restrict Q) :=
      hMap.integral_comp hE (fun x => inner ℝ (u x) (p x))
    _ = _ := by rw [integral_smul_measure,ENNReal.toReal_ofReal mass_pos.le,smul_eq_mul]

private theorem pullback_ae {Q : Set E4} {p : E4 → Prop}
    (he : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q)) :
    (∀ᵐ x ∂(vol.restrict Q), p x) ↔ ∀ᵐ z ∂(haar.restrict (physRead ⁻¹' Q)), p (physRead z) := by
  have h := he.ae_map_iff (μ := haar.restrict (physRead ⁻¹' Q)) (p := p)
  rwa [hMap.map_eq,Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr mass_pos).ne'] at h

run_cmd recordBoundary "SAME_PHYSICAL_DENSITY_AND_HAAR_PUSHFORWARD"

private theorem extend_cell_value {r : ℕ} {Q U : Set E4} (hU : MeasurableSet U) (hUQ : U ⊆ Q)
    (w : E4 → Color r) (hw : MemLp w 2 (vol.restrict U)) :
    ∃ f : floorLp r Q, (fun x => f x) =ᵐ[vol.restrict U] w := by
  have hm : MemLp (U.indicator w) 2 (vol.restrict Q) :=
    (memLp_indicator_iff_restrict hU).mpr (by rwa [Measure.restrict_restrict_of_subset hUQ])
  refine ⟨hm.toLp _,?_⟩
  have he := ae_restrict_of_ae (s := U) hm.coeFn_toLp
  rw [Measure.restrict_restrict_of_subset hUQ] at he
  filter_upwards [he,ae_restrict_mem hU] with x hx hxu
  exact hx.trans (indicator_of_mem hxu _)

private theorem periodic_weak_equation {r : ℕ} (Q U : Set E4) (hQ : MeasurableSet Q)
    (hQbox : Q ⊆ box) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (hE : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q))
    (ret : floorLp r Q →L[ℝ] HL r)
    (hRet : ∀ f : floorLp r Q, (fun z => ret f z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f (physRead z)))
    (P : (E4 → Color r) → E4 → Color r)
    (a : Fin 4 → Fin 4 → E4 → ℝ) (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r)
    (hRead : ∀ v, EqOn (periodicOp a b c v) (P v) Q)
    (hZero : ∀ v, Test U v → ∀ x ∉ U, P v x = 0)
    (u g : floorLp r Q)
    (hWeak : ∀ v, Test U v →
      (∫ x, inner ℝ (u x) (P v x) ∂(vol.restrict U)) = ∫ x, inner ℝ (g x) (v x) ∂(vol.restrict U)) :
    ∀ v, ContDiff ℝ ∞ v → Periodic v → tsupport v ⊆ sat U →
      (∫ z, inner ℝ (ret u z) (periodicOp a b c v (physRead z)) ∂haar) =
        ∫ z, inner ℝ (ret g z) (v (physRead z)) ∂haar := by
  obtain ⟨_,_,_,_,hBack⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      (Color r) U hU (hUQ.trans hQbox)
  intro v hv hp hsup
  obtain ⟨p,hpS,hpK,hpU,O,hO,hBox,hGerm⟩ := hBack v hv hp hsup
  have hG (x : E4) (hx : x ∈ Q) : p =ᶠ[𝓝 x] v := by
    have hxO := hBox (show x ∈ closedBox from fun i => ⟨(hQbox hx i).1.le,(hQbox hx i).2.le⟩)
    exact hGerm.eventuallyEq_of_mem (hO.mem_nhds hxO)
  have hPv (x : E4) (hx : x ∈ Q) : periodicOp a b c v x = P p x :=
    (periodic_germ a b c (hG x hx).symm).trans (hRead p hx)
  have hV (x : E4) (hx : x ∈ Q) : v x = p x := (hG x hx).eq_of_nhds.symm
  have hPairP :
      (∫ x, inner ℝ (u x) (periodicOp a b c v x) ∂(vol.restrict Q)) =
        ∫ x, inner ℝ (u x) (P p x) ∂(vol.restrict U) := by
    calc
      _ = ∫ x, inner ℝ (u x) (P p x) ∂(vol.restrict Q) :=
        integral_congr_ae ((ae_restrict_mem hQ).mono fun x hx => congrArg (inner ℝ (u x)) (hPv x hx))
      _ = _ := restrict_pair hUQ hU.measurableSet (fun x => u x) (P p) (hZero p ⟨hpS,hpK,hpU⟩)
  have hPairV : (∫ x, inner ℝ (g x) (v x) ∂(vol.restrict Q)) =
      ∫ x, inner ℝ (g x) (p x) ∂(vol.restrict U) := by
    calc
      _ = ∫ x, inner ℝ (g x) (p x) ∂(vol.restrict Q) :=
        integral_congr_ae ((ae_restrict_mem hQ).mono fun x hx => congrArg (inner ℝ (g x)) (hV x hx))
      _ = _ := restrict_pair hUQ hU.measurableSet (fun x => g x) p
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hpU h))
  rw [return_pair hQ hE hMap u (ret u) (hRet u) (periodicOp a b c v),
    return_pair hQ hE hMap g (ret g) (hRet g) v,hPairP,hPairV,hWeak p ⟨hpS,hpK,hpU⟩]

private theorem return_agrees_on_plateau {r : ℕ} {Q U : Set E4}
    (_hQ : MeasurableSet Q) (hU : MeasurableSet U) (hUQ : U ⊆ Q)
    (hE : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q))
    (f g : floorLp r Q) (u ur vr : HL r) (η : E4 → ℝ)
    (hη : ∀ x ∈ U, η x = 1)
    (hUr : (fun z => ur z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f (physRead z)))
    (hVrg : (fun z => vr z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => g (physRead z)))
    (hVru : (fun z => vr z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => u z))
    (hCut : (fun z => u z) =ᵐ[haar] fun z => η (physRead z) • ur z) :
    (fun x => g x) =ᵐ[vol.restrict U] (fun x => f x) := by
  let Qt := physRead ⁻¹' Q
  have hAll : ∀ᵐ z ∂(haar.restrict Qt), physRead z ∈ U → g (physRead z) = f (physRead z) := by
    apply ae_restrict_of_ae
    filter_upwards [hUr,hVrg,hVru,hCut] with z h1 h2 h3 h4 hzU
    have hzQ : z ∈ Qt := hUQ hzU
    have hg : vr z = g (physRead z) := h2.trans (indicator_of_mem hzQ _)
    have hu : vr z = u z := h3.trans (indicator_of_mem hzQ _)
    have hf : ur z = f (physRead z) := h1.trans (indicator_of_mem hzQ _)
    rw [← hg,hu,h4,hη _ hzU,one_smul,hf]
  have hQae := (pullback_ae (p := fun x => x ∈ U → g x = f x) hE hMap).mpr hAll
  have ha := ae_restrict_of_ae (s := U) hQae
  rw [Measure.restrict_restrict_of_subset hUQ] at ha
  filter_upwards [ha,ae_restrict_mem hU] with x hx hxu
  exact hx hxu

private theorem read_pair {r : ℕ} {Q U : Set E4}
    (hQ : MeasurableSet Q) (hU : MeasurableSet U) (hUQ : U ⊆ Q)
    (hE : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q))
    (u : HL r) (v : floorLp r Q) (ur : HL r)
    (hVr : (fun z => ur z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => v (physRead z)))
    (hUr : (fun z => ur z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => u z))
    (p : E4 → Color r) (hZero : ∀ x ∉ U, p x = 0) :
    (∫ z, inner ℝ (u z) (p (physRead z)) ∂haar) =
      mass * ∫ x, inner ℝ (v x) (p x) ∂(vol.restrict U) := by
  calc
    _ = ∫ z, inner ℝ (ur z) (p (physRead z)) ∂haar := by
      apply integral_congr_ae
      filter_upwards [hUr] with z hz
      by_cases h : z ∈ physRead ⁻¹' Q
      · rw [hz,indicator_of_mem h]
      · rw [hZero _ (fun hh => h (hUQ hh)),inner_zero_right,inner_zero_right]
    _ = mass * ∫ x, inner ℝ (v x) (p x) ∂(vol.restrict Q) := return_pair hQ hE hMap v ur hVr p
    _ = _ := congrArg (mass * ·) (restrict_pair hUQ hU (fun x => v x) p hZero)

private theorem weak_jet_readback {r : ℕ} {Q U : Set E4}
    (hQ : MeasurableSet Q) (hU : IsOpen U) (hUQ : U ⊆ Q) (hQbox : Q ⊆ box)
    (hE : MeasurableEmbedding physRead)
    (hMap : MeasurePreserving physRead (haar.restrict (physRead ⁻¹' Q)) (ENNReal.ofReal mass • vol.restrict Q))
    (read : HL r →L[ℝ] floorLp r Q) (ret : floorLp r Q →L[ℝ] HL r)
    (hRet : ∀ f : floorLp r Q, (fun z => ret f z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f (physRead z)))
    (hRound : ∀ f : HL r, (fun z => ret (read f) z) =ᵐ[haar] (physRead ⁻¹' Q).indicator (fun z => f z))
    (u du : HL r) (i : Fin 4)
    (hWeak : ∀ v, ContDiff ℝ ∞ v → Periodic v →
      (∫ z, inner ℝ (du z) (v (physRead z)) ∂haar) = -(∫ z, inner ℝ (u z) (part i v (physRead z)) ∂haar)) :
    ∀ p, Test U p →
      (∫ x, inner ℝ (read du x) (p x) ∂(vol.restrict U)) =
        -(∫ x, inner ℝ (read u x) (part i p x) ∂(vol.restrict U)) := by
  obtain ⟨_,_,hCell,hForward,_⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      (Color r) U hU (hUQ.trans hQbox)
  intro p hp
  obtain ⟨v,hv,hper,_,O,hO,hBox,hGerm⟩ := hForward p hp.1 hp.2.1 hp.2.2
  have hG (z : Torus) : v =ᶠ[𝓝 (physRead z)] p :=
    hGerm.eventuallyEq_of_mem (hO.mem_nhds (hBox (hCell z)))
  have h₀ :
      (∫ z, inner ℝ (du z) (v (physRead z)) ∂haar) = ∫ z, inner ℝ (du z) (p (physRead z)) ∂haar :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg (inner ℝ (du z)) (hG z).eq_of_nhds)
  have h₁ :
      (∫ z, inner ℝ (u z) (part i v (physRead z)) ∂haar) = ∫ z, inner ℝ (u z) (part i p (physRead z)) ∂haar :=
    integral_congr_ae (Filter.Eventually.of_forall fun z =>
      congrArg (inner ℝ (u z)) (part_germ (hG z) i).eq_of_nhds)
  have hZ (x : E4) (hx : x ∉ U) : p x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => hx (hp.2.2 he))
  have hDZ (x : E4) (hx : x ∉ U) : part i p x = 0 :=
    (part_germ (test_vanishes hp.2.2 hx) i).eq_of_nhds.trans (congrFun (part_zero (r := r) i) x)
  have h := hWeak v hv hper
  rw [h₀,h₁,
    read_pair hQ hU.measurableSet hUQ hE hMap du (read du) (ret (read du)) (hRet _) (hRound _) p hZ,
    read_pair hQ hU.measurableSet hUQ hE hMap u (read u) (ret (read u)) (hRet _) (hRound _) (part i p) hDZ,
    ← mul_neg] at h
  exact mul_left_cancel₀ mass_pos.ne' h

run_cmd recordBoundary "RECIPROCAL_WEAK_TEST_AND_SIGNED_PHYSICAL_JET_READBACK"

private theorem limit_integration_by_parts {r : ℕ}
    (v : ℕ → E4 → Color r)
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧ Periodic (v n))
    (uN dN : ℕ → HL r) (u du : HL r) (i : Fin 4)
    (hu : ∀ n, (fun z => uN n z) =ᵐ[haar] fun z => v n (physRead z))
    (hd : ∀ n, (fun z => dN n z) =ᵐ[haar] fun z => part i (v n) (physRead z))
    (hULim : Tendsto uN atTop (𝓝 u)) (hDLim : Tendsto dN atTop (𝓝 du))
    (p : E4 → Color r) (hp : ContDiff ℝ ∞ p) (hPer : Periodic p) :
    (∫ z, inner ℝ (du z) (p (physRead z)) ∂haar) =
      -(∫ z, inner ℝ (u z) (part i p (physRead z)) ∂haar) := by
  have hpD : ContDiff ℝ ∞ (part i p) := (hp.fderiv_right (by simp)).clm_apply contDiff_const
  let mp := (pinned1381% OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution read_mem)
    p hp.continuous
  let md := (pinned1381% OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution read_mem)
    (part i p) hpD.continuous
  let pL : HL r := mp.toLp _
  let dL : HL r := md.toLp _
  have hpl : (fun z => pL z) =ᵐ[haar] fun z => p (physRead z) := mp.coeFn_toLp
  have hdl : (fun z => dL z) =ᵐ[haar] fun z => part i p (physRead z) := md.coeFn_toLp
  have hl : Tendsto (fun n => inner ℝ (dN n) pL) atTop (𝓝 (inner ℝ du pL)) :=
    hDLim.inner tendsto_const_nhds
  have hr : Tendsto (fun n => -inner ℝ (uN n) dL) atTop (𝓝 (-inner ℝ u dL)) :=
    (hULim.inner tendsto_const_nhds).neg
  have hEach (n : ℕ) : inner ℝ (dN n) pL = -inner ℝ (uN n) dL := by
    have hLeft :=
      (pinned1381% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inner_congr_physical)
        (dN n) pL _ _ (hd n) hpl
    have hRight :=
      (pinned1381% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inner_congr_physical)
        (uN n) dL _ _ (hu n) hdl
    rw [hLeft,hRight]
    exact (pinned1381% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart first_ibp)
      (hv n) ⟨hp,hPer⟩ i
  have hLim := tendsto_nhds_unique_of_forall hl hr hEach
  rw [(pinned1381% OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution read_inner) du pL p hpl,
    (pinned1381% OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution read_inner) u dL (part i p) hdl] at hLim
  exact hLim

private theorem inner_l2_restrict {r : ℕ} {Q U : Set E4} (h : U ⊆ Q) (f : floorLp r Q) :
    ∃ g : floorLp r U, (fun x => g x) =ᵐ[vol.restrict U] (fun x => f x) := by
  have hm := (Lp.memLp f).mono_measure (Measure.restrict_mono_set vol h)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

private theorem physical_pair_congr {r : ℕ} {U : Set E4}
    {f g : E4 → Color r} (h : f =ᵐ[vol.restrict U] g) (p : E4 → Color r) :
    (∫ x, inner ℝ (f x) (p x) ∂(vol.restrict U)) =
      ∫ x, inner ℝ (g x) (p x) ∂(vol.restrict U) :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun y => inner ℝ y (p x)) hx)

run_cmd recordBoundary "ACTUAL_FOURIER_GRAPH_LIMITS_GIVE_BOTH_SIGNED_JETS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_normalized_local_reciprocal_equation_supplies_actual_measured_inner_h2 :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let EndA := A →L[ℝ] A;
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (gram : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA) (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) → gram x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let P := fun (v : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            δ (fun y => δ v j y) i x) +
          (∑ i : Fin 4, lower i x (δ v i x)) + zero x (v x);
      ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧
        ∀ (Rin Rout : ℝ), 0 < Rin → Rin < Rout → Rout < R →
        let outerBall := Metric.ball x₀ Rout;
        let innerBall := Metric.ball x₀ Rin;
        let phys := (vol.restrict outerBall).withDensity (fun x => ENNReal.ofReal (ρ x));
        let flat := vol.restrict innerBall;
        ∀ (u g : Lp A 2 phys),
          (∀ v, Test outerBall v →
            (∫ x : E, inner ℝ (u x) (P v x) ∂phys) =
              ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
          let w := fun x : E => ρ x • u x;
          let rhs := fun x : E => ρ x • g x;
          MemLp w 2 flat ∧ MemLp rhs 2 flat ∧
          (∀ v, Test innerBall v →
            (∫ x : E, inner ℝ (w x) (P v x) ∂flat) =
              ∫ x : E, inner ℝ (rhs x) (v x) ∂flat) ∧
          ∃ (dw : Fin 4 → Lp A 2 flat) (ddw : Fin 4 → Fin 4 → Lp A 2 flat),
            (∀ i v, Test innerBall v →
              (∫ x : E, inner ℝ (dw i x) (v x) ∂flat) =
                -(∫ x : E, inner ℝ (w x) (δ v i x) ∂flat)) ∧
            (∀ i j v, Test innerBall v →
              (∫ x : E, inner ℝ (ddw i j x) (v x) ∂flat) =
                -(∫ x : E, inner ℝ (dw j x) (δ v i x) ∂flat))


:= by
  classical
  intro r E A EndA G openBox volume0 dir0 δ Tst U x₀ hU hx₀ hBox
    gram lower zero ρ hg hPos hCenter hl hz hρ hρPos P
  let ε : ℝ := 1/32
  have hε : 0 < ε := by norm_num [ε]
  have hε' : ε < 1/16 := by norm_num [ε]
  have hSmall : 16*ε < 1 := by norm_num [ε]
  obtain ⟨V,hV,hxV,_,hVC,_,hCoeffs⟩ :=
    OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers.actual_normalized_chart_supplies_the_same_periodic_primal_and_adjoint_multipliers
      r U x₀ hU hx₀ hBox gram lower zero hg hPos hCenter hl hz ε hε hε'
  obtain ⟨s,hs,hsV⟩ := Metric.isOpen_iff.mp hV x₀ hxV
  let R := s/2
  have hR : 0 < R := by dsimp [R]; positivity
  let Q := Metric.closedBall x₀ R
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQV : Q ⊆ V := (Metric.closedBall_subset_ball (by dsimp [R]; linarith : R < s)).trans hsV
  have hQU : Q ⊆ U := hQV.trans (subset_closure.trans hVC)
  have hQbox : Q ⊆ box := hQU.trans hBox
  have hQne : Q.Nonempty := ⟨x₀,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨θ,_,_,_,_,_,a,b,c,ha,hb,hc,hPeriodic,hAbound,_,_,hRead,Au,Bu,Bs,Cu,Cs,_,hAu,hBu,hBs,hCu,hCs⟩ :=
    hCoeffs Q hQ hQV
  obtain ⟨hEmb,hMap,read,ret,hRet,hRound⟩ := haar_read_return (r := r) Q hQ hQbox
  obtain ⟨J,D,T,_,_,_,hJ,hD,hT,_,hFlat,_,_⟩ :=
    OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets.periodic_scalar_H2_inverse_and_jets_act_on_the_same_real_coefficient_L2 r
  refine ⟨R,hR,hQU,?_⟩
  run_tac liftM (recordBoundary "ONE_FIXED_PHYSICAL_BALL_AND_THE_SAME_PERIODIC_MULTIPLIERS")
  intro Rin Rout hRin hRout hRmax outer innerBall phys flat u g hWeak w rhs
  have hOQ : outer ⊆ Q := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hRmax.le)
  have hIO : innerBall ⊆ outer := Metric.ball_subset_ball hRout.le
  have hIQ : innerBall ⊆ Q := hIO.trans hOQ
  have hOuter : IsOpen outer := Metric.isOpen_ball
  have hInner : IsOpen innerBall := Metric.isOpen_ball
  obtain ⟨hMem,hWeight⟩ :=
    density_conversion (r := r) Q outer hQ hQne hOuter hOQ ρ (hρ.continuousOn.mono hQU)
      (fun x hx => hρPos x (hQU hx))
  have hWout : MemLp w 2 (vol.restrict outer) := hMem u
  have hGout : MemLp rhs 2 (vol.restrict outer) := hMem g
  have hWin : MemLp w 2 flat := hWout.mono_measure (Measure.restrict_mono_set vol hIO)
  have hGin : MemLp rhs 2 flat := hGout.mono_measure (Measure.restrict_mono_set vol hIO)
  have hOutWeak (v : E → A) (hv : Test outer v) :
      (∫ x, inner ℝ (w x) (P v x) ∂(vol.restrict outer)) =
        ∫ x, inner ℝ (rhs x) (v x) ∂(vol.restrict outer) := by
    change (∫ x, inner ℝ (ρ x • u x) (P v x) ∂(vol.restrict outer)) =
      ∫ x, inner ℝ (ρ x • g x) (v x) ∂(vol.restrict outer)
    rw [← hWeight u (P v),← hWeight g v]
    exact hWeak v hv
  have hInWeak (v : E → A) (hv : Test innerBall v) :
      (∫ x, inner ℝ (w x) (P v x) ∂flat) = ∫ x, inner ℝ (rhs x) (v x) ∂flat := by
    have hP0 (x : E) (hx : x ∉ innerBall) : P v x = 0 := local_op_zero gram lower zero hv.2.2 hx
    have hv0 (x : E) (hx : x ∉ innerBall) : v x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hv.2.2 hh))
    calc
      _ = ∫ x, inner ℝ (w x) (P v x) ∂(vol.restrict outer) :=
        (restrict_pair hIO hInner.measurableSet w (P v) hP0).symm
      _ = ∫ x, inner ℝ (rhs x) (v x) ∂(vol.restrict outer) :=
        hOutWeak v ⟨hv.1,hv.2.1,hv.2.2.trans hIO⟩
      _ = _ := restrict_pair hIO hInner.measurableSet rhs v hv0
  obtain ⟨uQ,huQ⟩ := extend_cell_value hOuter.measurableSet hOQ w hWout
  obtain ⟨gQ,hgQ⟩ := extend_cell_value hOuter.measurableSet hOQ rhs hGout
  have hLocalQ (v : E → A) (hv : Test outer v) :
      (∫ x, inner ℝ (uQ x) (P v x) ∂(vol.restrict outer)) =
        ∫ x, inner ℝ (gQ x) (v x) ∂(vol.restrict outer) := by
    rw [physical_pair_congr huQ (P v),physical_pair_congr hgQ v]
    exact hOutWeak v hv
  have hPRead (v : E → A) : EqOn (periodicOp a b c v) (P v) Q := fun x hx => hRead v x hx
  have hPZero (v : E → A) (hv : Test outer v) : ∀ x ∉ outer, P v x = 0 :=
    fun x hx => local_op_zero gram lower zero hv.2.2 hx
  have hWeakTor := periodic_weak_equation Q outer hQ.measurableSet hQbox hOuter hOQ
    hEmb hMap ret hRet P a b c hPRead hPZero uQ gQ hLocalQ
  obtain ⟨hW,_,_,_,_⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      (Color r) outer hOuter (hOQ.trans hQbox)
  obtain ⟨χ,η,hχ,hη,hχη,hχsupp,hηsupp,hηone⟩ :=
    two_periodic_cutoffs x₀ Rin Rout hRin hRout (hOQ.trans hQbox)
  have hLocal (v : E → A)
      (hv : ContDiff ℝ ∞ v ∧ Periodic v ∧ tsupport v ⊆ sat outer) :
      (∫ z, inner ℝ (ret uQ z) (periodicOp a b c v (physRead z)) ∂haar) =
        ∫ z, inner ℝ (ret gQ z) (v (physRead z)) ∂haar :=
    hWeakTor v hv.1 hv.2.1 hv.2.2
  have hLocalized :=
    OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution.the_same_local_periodic_l2_weak_solution_has_its_first_jets_and_inner_strong_h2_graph
      r J D T hJ hD hT hFlat a b c ε hε.le hSmall hAbound ha hb hc hPeriodic
      Au Bu Bs Cu Cs hAu hBu hBs hCu hCs (sat outer) χ η hW hχ hη hχη hχsupp hηsupp
      (ret uQ) (ret gQ) hLocal
  obtain ⟨uχ,uη,source,du,f,_,hUη,_,_,_,hJf,_⟩ := hLocalized
  have hCut : (fun z => J f z) =ᵐ[haar] fun z => η (physRead z) • ret uQ z := by
    rw [hJf]
    exact hUη
  run_tac liftM (recordBoundary "SAME_GIVEN_WEIGHTED_VALUES_ENTER_THE_OWNED_INNER_GRAPH")
  have hSameInner : (fun x => read (J f) x) =ᵐ[vol.restrict innerBall] (fun x => uQ x) :=
    return_agrees_on_plateau hQ.measurableSet hInner.measurableSet hIQ hEmb hMap
      uQ (read (J f)) (J f) (ret uQ) (ret (read (J f))) η hηone (hRet uQ) (hRet _) (hRound _) hCut
  have hUQinner := ae_restrict_of_ae (s := innerBall) huQ
  rw [Measure.restrict_restrict_of_subset hIO] at hUQinner
  have hRank0 : (fun x => read (J f) x) =ᵐ[vol.restrict innerBall] w := hSameInner.trans hUQinner
  obtain ⟨v,V₀,V₁,V₂,hv,hv₀,hv₁,hv₂,_,hL₀,hL₁,hL₂⟩ :=
    OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
      r J D T hJ hD hT f
  have hPer₁ (j : Fin 4) (n : ℕ) : ContDiff ℝ ∞ (part j (v n)) ∧ Periodic (part j (v n)) :=
    (pinned1381% OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution jet_smooth) (hv n) j
  have hHaarFirst (i : Fin 4) :=
    limit_integration_by_parts v hv V₀ (V₁ i) (J f) (D i f) i hv₀ (hv₁ i) hL₀ (hL₁ i)
  have hHaarSecond (i j : Fin 4) :=
    limit_integration_by_parts (fun n => part j (v n)) (hPer₁ j)
      (V₁ j) (V₂ i j) (D j f) (T i j f) i (hv₁ j) (hv₂ i j) (hL₁ j) (hL₂ i j)
  choose dw hDw using fun i => inner_l2_restrict hIQ (read (D i f))
  choose ddw hDDw using fun i j => inner_l2_restrict hIQ (read (T i j f))
  refine ⟨hWin,hGin,hInWeak,dw,ddw,?_,?_⟩
  · intro i p hp
    have he := weak_jet_readback hQ.measurableSet hInner hIQ hQbox hEmb hMap read ret
      hRet hRound (J f) (D i f) i (hHaarFirst i) p hp
    rw [physical_pair_congr (hDw i) p,← physical_pair_congr hRank0 (part i p)]
    exact he
  · intro i j p hp
    have he := weak_jet_readback hQ.measurableSet hInner hIQ hQbox hEmb hMap read ret
      hRet hRound (D j f) (T i j f) i (hHaarSecond i j) p hp
    rw [physical_pair_congr (hDDw i j) p,physical_pair_congr (hDw j) (part i p)]
    exact he

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2
