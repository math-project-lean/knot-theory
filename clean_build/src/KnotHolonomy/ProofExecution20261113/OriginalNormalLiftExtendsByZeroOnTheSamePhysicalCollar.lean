import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalLiftExtendsByZeroOnTheSamePhysicalCollar

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1057:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c3be6f7c5b3b_B1057_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1057" then
    IO.FS.withFile "B1057_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

set_option backward.isDefEq.respectTransparency false

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev n : Fin 4 := Fin.last 3
private abbrev b := S4StereographicMetric.basis
private abbrev N := b n
private abbrev B4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev B3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev S : Set X := sphere 0 1
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev V (O : OMap) : Set X := {x | 0 < inner ℝ x (O N)}
private abbrev height (z : X) := Real.sqrt (1 - ‖tang z‖ ^ 2)
private abbrev θ (O : OMap) (z : X) := O (tang z + height z • N)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev Gram (O : OMap) (z : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))

private theorem onb_apply (i : Fin 4) : B4 i = b i := by
  simp only [EuclideanSpace.basisFun_apply]
  rfl

private theorem coord_b (i j : Fin 4) : b i j = if j = i then 1 else 0 := by
  rw [← onb_apply, EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem t_coord (z : X) : t z = z n := by
  change inner ℝ z (b n) = z n
  rw [← onb_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private def join (w : Y × ℝ) : X :=
  WithLp.toLp 2 (Fin.lastCases w.2 (fun i : Fin 3 => w.1 i))

private def horizontal (z : X) : Y := WithLp.toLp 2 (fun i : Fin 3 => z i.castSucc)

private theorem join_tang_coord (w : Y × ℝ) (i : Fin 3) :
    join w i.castSucc = w.1 i := by
  change Fin.lastCases w.2 (fun j : Fin 3 => w.1 j) i.castSucc = w.1 i
  exact Fin.lastCases_castSucc i
private theorem join_normal_coord (w : Y × ℝ) : join w n = w.2 := by
  change Fin.lastCases w.2 (fun j : Fin 3 => w.1 j) (Fin.last 3) = w.2
  exact Fin.lastCases_last

private theorem X_ext {x y : X} (h : ∀ i : Fin 4, x i = y i) : x = y :=
  (WithLp.ext_iff 2).mpr (funext h)

private theorem Y_ext {x y : Y} (h : ∀ i : Fin 3, x i = y i) : x = y :=
  (WithLp.ext_iff 2).mpr (funext h)

private theorem join_eq (z : X) : join (horizontal z,t z) = z := by
  apply X_ext
  intro i
  refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
  · change join (horizontal z,t z) n = z n
    rw [join_normal_coord,t_coord]
  · exact join_tang_coord _ _

private theorem horizontal_join (w : Y × ℝ) : horizontal (join w) = w.1 :=
  Y_ext (join_tang_coord w)

private theorem norm_join (w : Y × ℝ) : ‖join w‖ ^ 2 = ‖w.1‖ ^ 2 + w.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
  simp only [join_tang_coord]
  rw [show join w (Fin.last 3) = w.2 from join_normal_coord w]

private def splitIso : WithLp 2 (Y × ℝ) ≃ₗᵢ[ℝ] X where
  toFun w := join w.ofLp
  invFun z := WithLp.toLp 2 (horizontal z,t z)
  left_inv w := by
    apply (WithLp.ext_iff 2).mpr
    exact Prod.ext (horizontal_join _) ((t_coord _).trans (join_normal_coord _))
  right_inv := join_eq
  map_add' w v := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (w.ofLp+v.ofLp) n = join w.ofLp n + join v.ofLp n
      simp only [join_normal_coord,Prod.snd_add]
    · change join (w.ofLp+v.ofLp) j.castSucc = join w.ofLp j.castSucc + join v.ofLp j.castSucc
      simp only [join_tang_coord,Prod.fst_add,PiLp.add_apply]
  map_smul' c w := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (c • w.ofLp) n = c • join w.ofLp n
      simp only [join_normal_coord]
      rfl
    · change join (c • w.ofLp) j.castSucc = c • join w.ofLp j.castSucc
      simp only [join_tang_coord]
      rfl
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join w.ofLp‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_join,WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]

private def inc : Y →ₗᵢ[ℝ] X where
  toFun y := join (y,0)
  map_add' y z := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (y+z,0) n = join (y,0) n + join (z,0) n
      simp only [join_normal_coord,add_zero]
    · change join (y+z,0) j.castSucc = join (y,0) j.castSucc + join (z,0) j.castSucc
      simp only [join_tang_coord,PiLp.add_apply]
  map_smul' a y := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (a • y,0) n = a • join (y,0) n
      simp only [join_normal_coord,smul_zero]
    · change join (a • y,0) j.castSucc = a • join (y,0) j.castSucc
      simp only [join_tang_coord,PiLp.smul_apply]
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join (y,0)‖ ^ 2 = ‖y‖ ^ 2
    simp only [norm_join,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

private theorem inc_basis (i : Fin 3) : inc (B3 i) = b i.castSucc := by
  apply X_ext
  intro j
  refine Fin.lastCases ?_ (fun k : Fin 3 => ?_) j
  · change join (B3 i,0) n = b i.castSucc n
    simp only [join_normal_coord,coord_b,ite_eq_right (show n ≠ i.castSucc from (Fin.castSucc_ne_last i).symm)]
  · change join (B3 i,0) k.castSucc = b i.castSucc k.castSucc
    rw [join_tang_coord,EuclideanSpace.basisFun_apply,coord_b]
    simp [EuclideanSpace.single,PiLp.single_apply]

private theorem t_join (y : Y) (a : ℝ) : t (join (y,a)) = a :=
  (t_coord _).trans (join_normal_coord _)

private theorem join_model (y : Y) (a : ℝ) : join (y,a) = inc y + a • N := by
  apply X_ext
  intro i
  refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
  · change join (y,a) n = join (y,0) n + a * b n n
    simp [join_normal_coord,coord_b]
  · change join (y,a) j.castSucc = join (y,0) j.castSucc + a * b n j.castSucc
    simp [join_tang_coord,coord_b,show j.castSucc ≠ n from Fin.castSucc_ne_last j]

private theorem tang_join (y : Y) (a : ℝ) : tang (join (y,a)) = inc y := by
  change join (y,a) - t (join (y,a)) • N = _
  rw [t_join,join_model,add_sub_cancel_right]

private theorem join_continuous : Continuous join := by
  have hc : Continuous (fun x : Y × ℝ => WithLp.toLp 2 x) := (WithLp.homeomorphProd 2 Y ℝ).symm.continuous
  exact splitIso.continuous.comp hc

private theorem join_measurePreserving :
    MeasurePreserving join ((volume : Measure Y).prod (volume : Measure ℝ)) (volume : Measure X) := by
  exact splitIso.measurePreserving.comp (WithLp.volume_preserving_toLp Y ℝ)

private abbrev W := Y × ℝ
private abbrev B : Set X := ball 0 1
private abbrev CBall : Set X := closedBall 0 1
private abbrev volX : Measure X := volume
private abbrev volW : Measure W := (volume : Measure Y).prod volume
private abbrev m : Measure W := (volume : Measure Y).prod ((volume : Measure ℝ).restrict (Ioo 0 1))
private abbrev μ : Measure X := volX.restrict B
private abbrev J (O : OMap) (z : X) :=
  tang (O.symm (‖z‖⁻¹ • z)) + (1-‖z‖) • N

private abbrev read (z : X) : W :=
  (WithLp.toLp 2 (fun i : Fin 3 => inner ℝ z (b i.castSucc)),t z)

private theorem coord_inner (z : X) (i : Fin 4) : inner ℝ z (b i) = z i := by
  rw [← onb_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private theorem read_value (z : X) : read z = (horizontal z,t z) :=
  Prod.ext (Y_ext (fun i => coord_inner z i.castSucc)) rfl

private theorem read_join (w : W) : read (join w) = w := by
  rw [read_value,horizontal_join,(t_coord (join w)).trans (join_normal_coord w)]

private theorem join_read (z : X) : join (read z) = z := by rw [read_value,join_eq]

private def readCLM : X →L[ℝ] W :=
  (splitIso.symm.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ Y ℝ)).toContinuousLinearMap

private theorem readCLM_value (z : X) : readCLM z = read z := (read_value z).symm

private theorem read_normal : readCLM N = ((0:Y),1) := by
  rw [readCLM_value,read_value]
  apply Prod.ext
  · apply Y_ext
    intro i
    change b n i.castSucc = 0
    rw [coord_b,ite_eq_right (Fin.castSucc_ne_last i)]
  · rw [t_coord,coord_b,ite_eq_left rfl]

private theorem inc_unique {v : Y →ₗᵢ[ℝ] X} (hv : ∀ i : Fin 3, v (B3 i) = b i.castSucc) :
    v = inc := by
  apply LinearIsometry.ext
  intro x
  have hm : v.toLinearMap = inc.toLinearMap := B3.toBasis.ext (fun i => (hv i).trans (inc_basis i).symm)
  exact congrArg (fun d : Y →ₗ[ℝ] X => d x) hm

private theorem join_embedding : MeasurableEmbedding join :=
  splitIso.toHomeomorph.measurableEmbedding.comp ((WithLp.homeomorphProd 2 Y ℝ).symm.measurableEmbedding)

private theorem join_integral_image (P : Set W) (hP : MeasurableSet P) (f : X → ℝ≥0∞) :
    (∫⁻ z in join '' P, f z ∂volX) = ∫⁻ x in P, f (join x) ∂volW := by
  rw [← lintegral_indicator (join_embedding.measurableSet_image.mpr hP),← lintegral_indicator hP,
    ← join_measurePreserving.lintegral_comp_emb join_embedding]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ P
  · rw [indicator_of_mem (mem_image_of_mem join hw),indicator_of_mem hw]
  · rw [indicator_of_notMem hw,indicator_of_notMem (fun he => hw (join_embedding.injective.mem_set_image.mp he))]

run_cmd recordBoundary "LITERAL_READ_AND_HAAR_SPLIT_MATCH_THE_SAME_B1047_INCLUSION"


private structure CollarFacts (O : OMap) : Prop where
  openU : IsOpen U
  openV : IsOpen (V O)
  smoothF : ContDiffOn ℝ ∞ (F O) U
  smoothJ : ContDiffOn ℝ ∞ (J O) (V O)
  mapF : MapsTo (F O) U (V O)
  mapJ : MapsTo (J O) (V O) U
  inverseF : ∀ z ∈ U, J O (F O z) = z
  inverseJ : ∀ x ∈ V O, F O (J O x) = x
  ball_iff : ∀ z ∈ U, F O z ∈ B ↔ 0 < t z
  sphere_iff : ∀ z ∈ U, F O z ∈ S ↔ t z = 0
  inward : ∀ z ∈ U, D O z N = -θ O z
  det_value : ∀ z ∈ U, |(D O z).toLinearMap.det| = Real.sqrt (Gram O z).det
  continuousGram : ContinuousOn (Gram O) U

private theorem collarFacts (O : OMap) : CollarFacts O := by
  obtain ⟨hU, _, hO, _⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  obtain ⟨hV, hF, hJ, hmF, hmJ, hl, hr, hD, _, hG, _⟩ := hO O
  refine ⟨hU,hV,hF,hJ,hmF,hmJ,hl,hr,?_,?_,?_,?_,hG⟩
  · exact fun z hz => (hD z hz).2.2.1
  · exact fun z hz => (hD z hz).2.2.2.1
  · exact fun z hz => (hD z hz).2.2.2.2.1
  · intro z hz
    obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := hD z hz
    exact hd

private abbrev K₀ (r τ : ℝ) : Set W := closedBall (0:Y) r ×ˢ Icc (-τ) τ
private abbrev Foot (O : OMap) (r τ : ℝ) : Set X := F O '' (join '' K₀ r τ)
private abbrev Q (O : OMap) : X → W := read ∘ J O

private theorem read_smooth (O : OMap) (h : CollarFacts O) : ContDiffOn ℝ ∞ (Q O) (V O) := by
  have hQ : Q O = readCLM ∘ J O := funext (fun x => (readCLM_value _).symm)
  rw [hQ]
  exact readCLM.contDiff.comp_contDiffOn h.smoothJ

private theorem join_rectangle_subset {r τ : ℝ} (hr : r < 1) (hτ : τ < 1) :
    join '' K₀ r τ ⊆ U := by
  rintro _ ⟨⟨y,a⟩,hy,rfl⟩
  change ‖tang (join (y,a))‖ < 1 ∧ t (join (y,a)) < 1
  rw [tang_join,inc.norm_map,t_join]
  exact ⟨(mem_closedBall_zero_iff.mp hy.1).trans_lt hr,hy.2.2.trans_lt hτ⟩

private theorem rectangle_compact (r τ : ℝ) : IsCompact (K₀ r τ) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

private theorem footprint_data (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hr : r < 1) (hτ : τ < 1) : IsCompact (Foot O r τ) ∧ Foot O r τ ⊆ V O := by
  have hK := (rectangle_compact r τ).image join_continuous
  have hU : join '' K₀ r τ ⊆ U := join_rectangle_subset hr hτ
  refine ⟨hK.image_of_continuousOn (h.smoothF.continuousOn.mono hU), ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.mapF (hU hz)

private def physical (O : OMap) (L : W → ℝ) : X → ℝ := by
  classical
  exact fun x => if x ∈ V O then L (read (J O x)) else 0

private theorem physical_on (O : OMap) (L : W → ℝ) {x : X} (hx : x ∈ V O) :
    physical O L x = L (Q O x) := by
  classical
  unfold physical
  rw [ite_eq_left hx]
  rfl

private theorem physical_pullback (O : OMap) (h : CollarFacts O) (L : W → ℝ) {z : X}
    (hz : z ∈ U) : physical O L (F O z) = L (read z) := by
  rw [physical_on O L (h.mapF hz)]
  change L (read (J O (F O z))) = _
  rw [h.inverseF z hz]

private theorem physical_zero (O : OMap) (h : CollarFacts O) {r τ : ℝ} {L : W → ℝ}
    (hL : tsupport L ⊆ K₀ r τ) {x : X} (hx : x ∉ Foot O r τ) :
    physical O L x = 0 := by
  classical
  by_cases hxV : x ∈ V O
  · rw [physical_on O L hxV]
    apply notMem_support.mp
    intro hxL
    have hK : read (J O x) ∈ K₀ r τ := hL (subset_tsupport L hxL)
    exact hx ⟨J O x,⟨read (J O x),hK,join_read _⟩,h.inverseJ x hxV⟩
  · exact ite_eq_right hxV

private theorem physical_germ_on (O : OMap) (h : CollarFacts O) (L : W → ℝ) {x : X}
    (hx : x ∈ V O) : physical O L =ᶠ[𝓝 x] L ∘ Q O := by
  filter_upwards [h.openV.mem_nhds hx] with y hy
  exact physical_on O L hy

private theorem physical_germ_zero (O : OMap) (hc : CollarFacts O) {r τ : ℝ}
    (hF : IsCompact (Foot O r τ)) {L : W → ℝ} (hL : tsupport L ⊆ K₀ r τ)
    {x : X} (hx : x ∉ Foot O r τ) :
    physical O L =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
  filter_upwards [hF.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact physical_zero O hc hL hy

private theorem physical_smooth_support (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hF : IsCompact (Foot O r τ)) (hSub : Foot O r τ ⊆ V O) {L : W → ℝ}
    (hLs : ContDiff ℝ ∞ L) (hL : tsupport L ⊆ K₀ r τ) :
    ContDiff ℝ ∞ (physical O L) ∧ HasCompactSupport (physical O L) ∧
      tsupport (physical O L) ⊆ Foot O r τ := by
  have hS : tsupport (physical O L) ⊆ Foot O r τ := by
    apply closure_minimal _ hF.isClosed
    intro x hx
    by_contra he
    exact hx (physical_zero O h hL he)
  refine ⟨?_,hF.of_isClosed_subset (isClosed_tsupport _) hS,hS⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ V O
  · exact (hLs.comp_contDiffOn (read_smooth O h) x hx).contDiffAt (h.openV.mem_nhds hx)
      |>.congr_of_eventuallyEq (physical_germ_on O h L hx)
  · have hxF : x ∉ Foot O r τ := by
      exact fun hxF' => hx (hSub hxF')
    exact contDiffAt_const.congr_of_eventuallyEq (physical_germ_zero O h hF hL hxF)

private theorem closedBall_unique : UniqueDiffOn ℝ CBall := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall (0:X) one_ne_zero]
  exact ⟨0,by simp⟩

private theorem physical_trace (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hF : IsCompact (Foot O r τ)) (hSub : Foot O r τ ⊆ V O) {L : W → ℝ}
    (hLs : ContDiff ℝ ∞ L) (hL : tsupport L ⊆ K₀ r τ)
    (hL0 : ∀ y : Y, L (y,0) = 0) (hu : ContDiff ℝ ∞ (physical O L))
    (x : X) (hx : x ∈ S) :
    physical O L x = 0 ∧
      (x ∈ V O → fderivWithin ℝ (physical O L) CBall x x =
        -fderiv ℝ L (read (J O x)) (0,1)) ∧
      (x ∉ V O → fderivWithin ℝ (physical O L) CBall x x = 0) := by
  have hxC : x ∈ CBall := sphere_subset_closedBall hx
  have hWithin := (hu.differentiable (by simp) x).fderivWithin (closedBall_unique x hxC)
  rw [hWithin]
  by_cases hxV : x ∈ V O
  · let z := J O x
    have hz : z ∈ U := h.mapJ hxV
    have he : F O z = x := h.inverseJ x hxV
    have hS' : F O z ∈ S := by rw [he]; exact hx
    have ht : t z = 0 := (h.sphere_iff z hz).mp hS'
    have hθ : θ O z = x := by simpa only [F,ht,sub_zero,one_smul] using he
    have hValue : physical O L x = 0 := by
      rw [physical_on O L hxV]
      change L (read z) = _
      change L ((read z).1,t z) = 0
      rw [ht]
      exact hL0 _
    have hGerm : (physical O L ∘ F O) =ᶠ[𝓝 z] L ∘ read := by
      filter_upwards [h.openU.mem_nhds hz] with a ha
      exact physical_pullback O h L ha
    have hDz : HasFDerivAt (F O) (D O z) z :=
      (((h.smoothF z hz).contDiffAt (h.openU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hDF : HasFDerivAt (physical O L ∘ F O)
        ((fderiv ℝ (physical O L) x).comp (D O z)) z := by
      have hg := ((hu.differentiable (by simp) (F O z)).hasFDerivAt.comp z hDz)
      rw [he] at hg
      exact hg
    have hDR : HasFDerivAt (L ∘ read) ((fderiv ℝ L (read z)).comp readCLM) z := by
      have hr : (readCLM : X → W) = read := funext readCLM_value
      have hg := ((hLs.differentiable (by simp) (readCLM z)).hasFDerivAt.comp z
        (readCLM.hasFDerivAt : HasFDerivAt readCLM readCLM z))
      rw [hr] at hg
      exact hg
    have hDC := hDF.fderiv.symm.trans (hGerm.fderiv_eq.trans hDR.fderiv)
    have hn := congrArg (fun A : X →L[ℝ] ℝ => A N) hDC
    change fderiv ℝ (physical O L) x (D O z N) = fderiv ℝ L (read z) (readCLM N) at hn
    rw [h.inward z hz,hθ,read_normal,map_neg] at hn
    exact ⟨hValue,fun _ => by linarith only [hn],fun hNot => (hNot hxV).elim⟩
  · have hG := physical_germ_zero O h hF hL (fun hxF => hxV (hSub hxF))
    have hd : fderiv ℝ (physical O L) x = 0 := hG.fderiv_eq.trans ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv)
    exact ⟨hG.self_of_nhds,fun hV => (hxV hV).elim,fun _ => by rw [hd,zero_apply]⟩

run_cmd recordBoundary "SAME_B954_INVERSE_SMOOTH_ZERO_EXTENSION_AND_OUTWARD_TRACE"


private abbrev e : Fin 4 → W := Fin.cases ((0:Y), (1:ℝ)) (fun j : Fin 3 => (B3 j,0))
private abbrev d (v : W → ℝ) (i : Fin 4) (x : W) := fderiv ℝ v x (e i)
private abbrev pD (u : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)
private abbrev dc (u : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ u CBall x (b i)

private def flatCoord : Fin 4 → W →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.snd ℝ Y ℝ)
    (fun i : Fin 3 => (innerSL ℝ (B3 i)).comp (ContinuousLinearMap.fst ℝ Y ℝ))

private theorem coordinates_sum (x : W) : (∑ k : Fin 4, flatCoord k x • e k) = x := by
  rw [Fin.sum_univ_succ]
  have hf (j : Fin 3) : flatCoord j.succ x = inner ℝ (B3 j) x.1 := rfl
  change x.2 • ((0:Y), (1:ℝ)) + ∑ j : Fin 3, flatCoord j.succ x • (B3 j, (0:ℝ)) = x
  simp_rw [hf]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_zero,Prod.fst_sum,zero_add]
    exact B3.sum_repr' x.1
  · simp [Prod.snd_sum]

private theorem d_smooth {f : W → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d f i) := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem pD_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (pD f i) := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private def coeff (O : OMap) (i k : Fin 4) (x : X) :=
  flatCoord k (fderiv ℝ (Q O) x (b i))

private theorem coeff_smooth (O : OMap) (h : CollarFacts O) (i k : Fin 4) :
    ContDiffOn ℝ ∞ (coeff O i k) (V O) := by
  have hq : ContDiffOn ℝ ∞ (fderiv ℝ (Q O)) (V O) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen h.openV).mp (read_smooth O h)).2
  exact (flatCoord k).contDiff.comp_contDiffOn (hq.clm_apply contDiffOn_const)

private theorem read_direction (O : OMap) (h : CollarFacts O) {f : W → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 4) {x : X} (hx : x ∈ V O) :
    pD (f ∘ Q O) i x = ∑ k, coeff O i k x * d f k (Q O x) := by
  have hQ := (((read_smooth O h) x hx).contDiffAt (h.openV.mem_nhds hx)).differentiableAt (by simp)
  have he := ((hf.differentiable (by simp) (Q O x)).hasFDerivAt.comp x hQ.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ Q O) x (b i) = _
  rw [he,ContinuousLinearMap.comp_apply]
  let v := fderiv ℝ (Q O) x (b i)
  change fderiv ℝ f (Q O x) v = _
  calc
    _ = fderiv ℝ f (Q O x) (∑ k : Fin 4, flatCoord k v • e k) :=
      congrArg (fderiv ℝ f (Q O x)) (coordinates_sum v).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,coeff,v,d]

private theorem physical_first (O : OMap) (h : CollarFacts O) {L : W → ℝ}
    (hL : ContDiff ℝ ∞ L) (i : Fin 4) {x : X} (hx : x ∈ V O) :
    pD (physical O L) i x = ∑ k, coeff O i k x * d L k (Q O x) :=
  (congrArg (fun A : X →L[ℝ] ℝ => A (b i)) (physical_germ_on O h L hx).fderiv_eq).trans
    (read_direction O h hL i hx)

run_cmd recordBoundary "FIRST_PHYSICAL_CHAIN_RULE"

private theorem physical_second (O : OMap) (h : CollarFacts O) {L : W → ℝ}
    (hL : ContDiff ℝ ∞ L) (i j : Fin 4) {x : X} (hx : x ∈ V O) :
    pD (pD (physical O L) i) j x =
      ∑ k, (pD (coeff O i k) j x * d L k (Q O x) +
          coeff O i k x * ∑ l, coeff O j l x * d (d L k) l (Q O x)) := by
  let a := fun k : Fin 4 => coeff O i k
  let f := fun k : Fin 4 => d L k ∘ Q O
  let g : Fin 4 → X → ℝ := fun k => a k * f k
  have he : pD (physical O L) i =ᶠ[𝓝 x] fun y => ∑ k, g k y := by
    filter_upwards [h.openV.mem_nhds hx] with y hy
    exact physical_first O h hL i hy
  have ha (k : Fin 4) : DifferentiableAt ℝ (a k) x :=
    (((coeff_smooth O h i k) x hx).contDiffAt (h.openV.mem_nhds hx)).differentiableAt (by simp)
  have hf (k : Fin 4) : DifferentiableAt ℝ (f k) x := by
    exact ((d_smooth hL k).differentiable (by simp) (Q O x)).comp x
      ((((read_smooth O h) x hx).contDiffAt (h.openV.mem_nhds hx)).differentiableAt (by simp))
  have hs : fderiv ℝ (fun y => ∑ k, g k y) x = ∑ k, fderiv ℝ (g k) x :=
    fderiv_fun_sum (A := g) (u := Finset.univ) (fun k _ => (ha k).mul (hf k))
  change fderiv ℝ (pD (physical O L) i) x (b j) = _
  calc
    _ = (∑ k, fderiv ℝ (g k) x) (b j) :=
      congrArg (fun A : X →L[ℝ] ℝ => A (b j)) (he.fderiv_eq.trans hs)
    _ = ∑ k, fderiv ℝ (g k) x (b j) := by simp only [sum_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hK := congrArg (fun A : X →L[ℝ] ℝ => A (b j))
        ((ha k).hasFDerivAt.mul (hf k).hasFDerivAt).fderiv
      change fderiv ℝ (g k) x (b j) =
        a k x * pD (f k) j x + f k x * pD (a k) j x at hK
      refine hK.trans ?_
      have hv : pD (f k) j x = ∑ l, coeff O j l x * d (d L k) l (Q O x) :=
        read_direction O h (d_smooth hL k) j hx
      calc
        _ = a k x * (∑ l, coeff O j l x * d (d L k) l (Q O x)) + f k x * pD (a k) j x :=
          congrArg (fun u : ℝ => a k x * u + f k x * pD (a k) j x) hv
        _ = _ := by
          change a k x * (∑ l, coeff O j l x * d (d L k) l (Q O x)) + f k x * pD (a k) j x =
            pD (a k) j x * f k x + a k x * (∑ l, coeff O j l x * d (d L k) l (Q O x))
          exact (add_comm _ _).trans (congrArg (fun u : ℝ =>
            u + a k x * ∑ l, coeff O j l x * d (d L k) l (Q O x)) (mul_comm _ _))

run_cmd recordBoundary "SECOND_PHYSICAL_CHAIN_RULE"

private theorem physical_jets_zero (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hF : IsCompact (Foot O r τ)) {L : W → ℝ} (hL : tsupport L ⊆ K₀ r τ)
    {x : X} (hx : x ∉ Foot O r τ) :
    physical O L x = 0 ∧ (∀ i, pD (physical O L) i x = 0) ∧
      ∀ i j, pD (pD (physical O L) i) j x = 0 := by
  have hd {y : X} (hy : y ∉ Foot O r τ) (i : Fin 4) : pD (physical O L) i y = 0 := by
    have he := physical_germ_zero O h hF hL hy
    change fderiv ℝ (physical O L) y (b i) = 0
    rw [he.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) y).fderiv,zero_apply]
  refine ⟨physical_zero O h hL hx,hd hx,fun i j => ?_⟩
  have he : pD (physical O L) i =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [hF.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hd hy i
  change fderiv ℝ (pD (physical O L) i) x (b j) = 0
  rw [he.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).fderiv,zero_apply]

private theorem within_first_eq {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    dc u i =ᵐ[μ] pD u i := by
  filter_upwards [ae_restrict_mem (μ := volX) isOpen_ball.measurableSet] with x hx
  change fderivWithin ℝ u CBall x (b i) = fderiv ℝ u x (b i)
  rw [(hu.differentiable (by simp) x).fderivWithin (closedBall_unique x (ball_subset_closedBall hx))]

private theorem within_second_eq {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 4) :
    dc (dc u i) j =ᵐ[μ] pD (pD u i) j := by
  filter_upwards [ae_restrict_mem (μ := volX) isOpen_ball.measurableSet] with x hx
  have he : dc u i =ᶠ[𝓝 x] pD u i := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change fderivWithin ℝ u CBall y (b i) = fderiv ℝ u y (b i)
    rw [(hu.differentiable (by simp) y).fderivWithin (closedBall_unique y (ball_subset_closedBall hy))]
  change fderivWithin ℝ (dc u i) CBall x (b j) = fderiv ℝ (pD u i) x (b j)
  have hn : CBall ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  exact congrArg (fun A : X →L[ℝ] ℝ => A (b j))
    ((fderivWithin_of_mem_nhds (f := dc u i) hn).trans he.fderiv_eq)

run_cmd recordBoundary "FIRST_SECOND_CHAIN_RULES_IN_THE_ACTUAL_FIXED_DIRECTIONS"


private abbrev powAbs (p a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|a|^p)
private abbrev pen (a p : ℝ) := ENNReal.ofReal (a^p)
private abbrev mom (p : ℝ) (v : W → ℝ) := ∫⁻ x : W, powAbs p (v x) ∂m
private abbrev slab₂ (p : ℝ) (v : W → ℝ) :=
  mom p v + (∑ i : Fin 4, mom p (d v i)) + ∑ i : Fin 4, ∑ j : Fin 4, mom p (d (d v i) j)
private abbrev jetPoint (p : ℝ) (v : W → ℝ) (x : W) :=
  powAbs p (v x) + (∑ i : Fin 4, powAbs p (d v i x)) +
    ∑ i : Fin 4, ∑ j : Fin 4, powAbs p (d (d v i) j x)
private abbrev physMom (p : ℝ) (g : X → ℝ) := ∫⁻ x : X, powAbs p (g x) ∂μ
private abbrev lp (p : ℝ) (f : X → ℝ) := (eLpNorm f (ENNReal.ofReal p) μ).toReal

private theorem mpow_meas (p : ℝ) : Measurable (powAbs p) := by fun_prop
private theorem pen_meas (p : ℝ) : Measurable (fun z : ℝ => pen z p) := by fun_prop

private theorem power_mul_arg (p : ℝ) (a b : ℝ) :
    powAbs p (a*b) = powAbs p a * powAbs p b := by
  unfold powAbs
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]

private theorem power_bound {p a M : ℝ} (hp : 0 ≤ p) (ha : |a| ≤ M) :
    powAbs p a ≤ pen M p :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ha hp)

private theorem powAbs_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (a : ι → ℝ) :
    powAbs p (∑ i, a i) ≤ pen (Fintype.card ι : ℝ) p * ∑ i, powAbs p (a i) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) Finset.univ_nonempty
  have h : |∑ i, a i| ≤ (Fintype.card ι : ℝ) * |a j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ i, |a i|) ≤ ∑ _ : ι, |a j| := Finset.sum_le_sum hj
      _ = _ := by simp
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h hp)).trans ?_
  change pen ((Fintype.card ι : ℝ) * |a j|) p ≤ _
  unfold pen
  rw [Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  gcongr
  exact Finset.single_le_sum (f := fun i => powAbs p (a i))
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem one_point_terms (p : ℝ) (f : W → ℝ) (x : W) :
    powAbs p (f x) ≤ jetPoint p f x ∧
    (∀ i : Fin 4, powAbs p (d f i x) ≤ jetPoint p f x) ∧
    ∀ i j : Fin 4, powAbs p (d (d f i) j x) ≤ jetPoint p f x := by
  refine ⟨(le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le),?_,?_⟩
  · intro i
    have hi : powAbs p (d f i x) ≤ ∑ k : Fin 4, powAbs p (d f k x) :=
      Finset.single_le_sum (f := fun k : Fin 4 => powAbs p (d f k x))
        (fun _ _ => zero_le) (Finset.mem_univ i)
    exact hi.trans ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  · intro i j
    have h₁ : powAbs p (d (d f i) j x) ≤ ∑ k : Fin 4, powAbs p (d (d f i) k x) :=
      Finset.single_le_sum (f := fun k : Fin 4 => powAbs p (d (d f i) k x))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    have h₂ : (∑ k : Fin 4, powAbs p (d (d f i) k x)) ≤
        ∑ l : Fin 4, ∑ k : Fin 4, powAbs p (d (d f l) k x) :=
      Finset.single_le_sum (f := fun l : Fin 4 => ∑ k : Fin 4, powAbs p (d (d f l) k x))
        (fun _ _ => zero_le) (Finset.mem_univ i)
    exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le))

private theorem finite_sum4_bound {p : ℝ} (hp : 0 ≤ p) (a : Fin 4 → ℝ) (C : ℝ≥0∞)
    (h : ∀ i, powAbs p (a i) ≤ C) :
    powAbs p (∑ i, a i) ≤ pen 4 p * (4*C) := by
  have hsum : (∑ i, powAbs p (a i)) ≤ ∑ _ : Fin 4, C := Finset.sum_le_sum (fun i _ => h i)
  refine (powAbs_sum_bound p hp a).trans ?_
  simpa [nsmul_eq_mul] using mul_le_mul' (le_rfl : pen 4 p ≤ pen 4 p) hsum

private theorem pair_power_add {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    powAbs p (a+b) ≤ pen 2 p * (powAbs p a + powAbs p b) := by
  have h := powAbs_sum_bound p hp (![a,b] : Fin 2 → ℝ)
  simpa [Fin.sum_univ_two] using h

private theorem finite_abs_bounds {ι : Type} [Fintype ι] {K : Set X}
    (hK : IsCompact K) (a : ι → X → ℝ) (ha : ∀ i, ContinuousOn (a i) K) :
    ∃ B ≥ (1:ℝ), ∀ i x, x ∈ K → |a i x| ≤ B := by
  classical
  have h (i : ι) : ∃ M ≥ (1:ℝ), ∀ x, x ∈ K → |a i x| ≤ M := by
    obtain ⟨M,hM⟩ := hK.bddAbove_image (ha i).abs
    exact ⟨max M 1,le_max_right _ _,fun x hx => (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
  choose M hM hX using h
  have hNonneg (i : ι) : 0 ≤ M i := zero_le_one.trans (hM i)
  refine ⟨1+∑ i, M i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hNonneg i)),?_⟩
  intro i x hx
  exact (hX i x hx).trans ((Finset.single_le_sum (f := M) (fun l _ => hNonneg l)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

private theorem pointwise_jet_bound (O : OMap) (h : CollarFacts O) {r τ p : ℝ}
    (hp : 0 ≤ p) (hK : IsCompact (Foot O r τ)) (hV : Foot O r τ ⊆ V O) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ L : W → ℝ, ContDiff ℝ ∞ L →
      ∀ x ∈ Foot O r τ,
        powAbs p (physical O L x) ≤ C*jetPoint p L (Q O x) ∧
        (∀ i, powAbs p (pD (physical O L) i x) ≤ C*jetPoint p L (Q O x)) ∧
        ∀ i j, powAbs p (pD (pD (physical O L) i) j x) ≤ C*jetPoint p L (Q O x) := by
  let a : ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)) → X → ℝ :=
    Sum.elim (fun i => coeff O i.1 i.2) (fun i => pD (coeff O i.1 i.2.1) i.2.2)
  have ha (i) : ContinuousOn (a i) (Foot O r τ) := by
    rcases i with ⟨j,k⟩ | ⟨j,k,l⟩
    · exact (coeff_smooth O h j k).continuousOn.mono hV
    · have h₁ := ((contDiffOn_infty_iff_fderiv_of_isOpen h.openV).mp (coeff_smooth O h j k)).2
      exact (h₁.clm_apply contDiffOn_const).continuousOn.mono hV
  obtain ⟨B,_,hB⟩ := finite_abs_bounds hK a ha
  let K0 := pen B p
  let K1 := pen 4 p * (4*K0)
  let K2 := pen 4 p * (4*(pen 2 p*(K0+K0*K1)))
  let C := 1+K1+K2
  have h0 : K0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : K1 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) h0)
  have h2 : K2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨h0,ENNReal.mul_ne_top h0 h1⟩)))
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by simp,h1⟩,h2⟩
  refine ⟨C,by dsimp only [C]; positivity,hC,?_⟩
  intro L hL x hx
  let T := jetPoint p L (Q O x)
  have hTerms := one_point_terms p L (Q O x)
  have hI (i k : Fin 4) : |coeff O i k x| ≤ B := hB (Sum.inl (i,k)) x hx
  have hJ (i k j : Fin 4) : |pD (coeff O i k) j x| ≤ B := hB (Sum.inr (i,k,j)) x hx
  have hmul {c v : ℝ} {M : ℝ≥0∞} (hc : |c| ≤ B) (hv : powAbs p v ≤ M) :
      powAbs p (c*v) ≤ K0*M := by
    rw [power_mul_arg]
    exact mul_le_mul' (power_bound hp hc) hv
  have c₀ : (1:ℝ≥0∞) ≤ C := (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have c₁ : K1 ≤ C := (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have c₂ : K2 ≤ C := le_add_of_nonneg_left zero_le
  refine ⟨?_,?_,?_⟩
  · rw [physical_on O L (hV hx)]
    exact hTerms.1.trans (by simpa only [one_mul] using mul_le_mul' c₀ (le_rfl : T ≤ T))
  · intro i
    rw [physical_first O h hL i (hV hx)]
    have h := finite_sum4_bound hp _ (K0*T) (fun k => hmul (hI i k) (hTerms.2.1 k))
    refine h.trans ?_
    rw [show pen 4 p*(4*(K0*T)) = K1*T by dsimp only [K1]; ring]
    exact mul_le_mul' c₁ le_rfl
  · intro i j
    rw [physical_second O h hL i j (hV hx)]
    have hInner (k : Fin 4) : powAbs p (∑ l, coeff O j l x * d (d L k) l (Q O x)) ≤ K1*T := by
      refine (finite_sum4_bound hp _ (K0*T) (fun l => hmul (hI j l) (hTerms.2.2 k l))).trans_eq ?_
      dsimp only [K1]
      ring
    have hTerm (k : Fin 4) :
        powAbs p (pD (coeff O i k) j x * d L k (Q O x) +
          coeff O i k x * ∑ l, coeff O j l x * d (d L k) l (Q O x)) ≤
        (pen 2 p*(K0+K0*K1))*T := by
      refine (pair_power_add hp _ _).trans ?_
      have hA := hmul (hJ i k j) (hTerms.2.1 k)
      have hB' := hmul (hI i k) (hInner k)
      exact (mul_le_mul' le_rfl (add_le_add hA hB')).trans_eq (by ring)
    refine (finite_sum4_bound hp _ _ hTerm).trans ?_
    rw [show pen 4 p*(4*((pen 2 p*(K0+K0*K1))*T)) = K2*T by dsimp only [K2]; ring]
    exact mul_le_mul' c₂ le_rfl

private theorem finite_moment (p : ℝ) (hp : 0 < p) {f : W → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : mom p f < ⊤ := by
  have hm : Continuous (fun a : W => |f a| ^ p) := hf.abs.rpow_const (fun _ => Or.inr hp.le)
  have hg : HasCompactSupport (fun a : W => |f a| ^ p) :=
    hc.comp_left (g := fun r => |r|^p) (by simp [Real.zero_rpow hp.ne'])
  have hi : Integrable (fun a : W => |f a| ^ p) m := hm.integrable_of_hasCompactSupport hg
  change (∫⁻ a : W, ENNReal.ofReal (|f a| ^ p) ∂m) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_lt_top
  · exact Eventually.of_forall (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

private theorem slab_finite (p : ℝ) (hp : 0 < p) {L : W → ℝ}
    (hL : ContDiff ℝ ∞ L) (hK : HasCompactSupport L) : slab₂ p L < ⊤ := by
  have hFirst (i) : HasCompactSupport (d L i) := hK.fderiv_apply ℝ (e i)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨finite_moment p hp hL.continuous hK,
      ENNReal.sum_lt_top.mpr (fun i _ => finite_moment p hp (d_smooth hL i).continuous (hFirst i))⟩,
    ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.sum_lt_top.mpr (fun j _ =>
      finite_moment p hp (d_smooth (d_smooth hL i) j).continuous ((hFirst i).fderiv_apply ℝ (e j))))⟩

private theorem point_integral (p : ℝ) {L : W → ℝ} (hL : ContDiff ℝ ∞ L) :
    (∫⁻ x, jetPoint p L x ∂m) = slab₂ p L := by
  have h0 : Measurable (fun x => powAbs p (L x)) := (mpow_meas p).comp hL.continuous.measurable
  have h1 (i : Fin 4) : Measurable (fun x => powAbs p (d L i x)) :=
    (mpow_meas p).comp (d_smooth hL i).continuous.measurable
  have h2 (i j : Fin 4) : Measurable (fun x => powAbs p (d (d L i) j x)) :=
    (mpow_meas p).comp (d_smooth (d_smooth hL i) j).continuous.measurable
  have hsum : Measurable (fun x => powAbs p (L x) + ∑ i : Fin 4, powAbs p (d L i x)) :=
    h0.add (Finset.measurable_sum _ (fun i _ => h1 i))
  have hsum2 (i : Fin 4) : Measurable (fun x => ∑ j : Fin 4, powAbs p (d (d L i) j x)) :=
    Finset.measurable_sum _ (fun j _ => h2 i j)
  change (∫⁻ x, (powAbs p (L x) + ∑ i : Fin 4, powAbs p (d L i x)) +
    (∑ i : Fin 4, ∑ j : Fin 4, powAbs p (d (d L i) j x)) ∂m) = _
  rw [lintegral_add_left hsum, lintegral_add_left h0,
    lintegral_finsetSum Finset.univ (fun i _ => hsum2 i),
    lintegral_finsetSum Finset.univ (fun i _ => h1 i)]
  unfold slab₂ mom
  congr 2
  funext i
  exact lintegral_finsetSum Finset.univ (fun j _ => h2 i j)

run_cmd recordBoundary "FINITE_FIXED_CHAIN_COEFFICIENTS_CONTROL_ALL_ACTUAL_POINTWISE_JETS"


private abbrev Strip : Set W := (univ : Set Y) ×ˢ Ioo (0:ℝ) 1

private theorem footprint_on_ball (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hr : r < 1) (hτ : τ < 1) :
    F O '' (join '' (K₀ r τ ∩ Strip)) = Foot O r τ ∩ B := by
  apply subset_antisymm
  · rintro x ⟨z,⟨w,⟨hw,hs⟩,rfl⟩,rfl⟩
    have hz : join w ∈ U := join_rectangle_subset hr hτ ⟨w,hw,rfl⟩
    refine ⟨⟨join w,⟨w,hw,rfl⟩,rfl⟩,(h.ball_iff (join w) hz).mpr ?_⟩
    rw [t_join]
    exact hs.2.1
  · rintro x ⟨⟨z,⟨w,hw,rfl⟩,rfl⟩,hx⟩
    have hz : join w ∈ U := join_rectangle_subset hr hτ ⟨w,hw,rfl⟩
    have ht : 0 < t (join w) := (h.ball_iff (join w) hz).mp hx
    have h₁ : t (join w) < 1 := hz.2
    rw [t_join] at ht h₁
    exact ⟨join w,⟨w,⟨hw,⟨mem_univ _,ht,h₁⟩⟩,rfl⟩,rfl⟩

private theorem transport_moments (O : OMap) (h : CollarFacts O) {r τ : ℝ}
    (hr : r < 1) (hτ : τ < 1) (hFoot : IsCompact (Foot O r τ)) :
    ∃ M : ℝ≥0∞, 0 < M ∧ M ≠ ⊤ ∧
    ∀ (f : X → ℝ≥0∞) (v : W → ℝ≥0∞) (K : ℝ≥0∞), Measurable v →
      (∀ x ∉ Foot O r τ, f x = 0) →
      (∀ x ∈ Foot O r τ, f x ≤ K*v (Q O x)) →
      (∫⁻ x, f x ∂μ) ≤ (M*K) * ∫⁻ y, v y ∂m := by
  let A := K₀ r τ ∩ Strip
  let T := join '' A
  have hImg : F O '' T = Foot O r τ ∩ B := footprint_on_ball O h hr hτ
  have hTU : T ⊆ U := by
    exact (Set.image_mono inter_subset_left).trans (join_rectangle_subset hr hτ)
  have hAM : MeasurableSet A :=
    (measurableSet_closedBall.prod measurableSet_Icc).inter
      (MeasurableSet.univ.prod measurableSet_Ioo)
  have hTM : MeasurableSet T := join_embedding.measurableSet_image.mpr hAM
  have hd (z : X) (hz : z ∈ T) : HasFDerivWithinAt (F O) (D O z) T z :=
    (((h.smoothF z (hTU hz)).contDiffAt (h.openU.mem_nhds (hTU hz))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (F O) T := by
    intro x hx y hy he
    exact (h.inverseF x (hTU hx)).symm.trans ((congrArg (J O) he).trans (h.inverseF y (hTU hy)))
  have hs : ContinuousOn (fun z => Real.sqrt (Gram O z).det) U :=
    (Real.continuous_sqrt.comp continuous_id.matrix_det).comp_continuousOn h.continuousGram
  obtain ⟨R,hR⟩ := ((rectangle_compact r τ).image join_continuous).bddAbove_image
    (hs.mono (join_rectangle_subset hr hτ))
  let R₀ := max 1 R
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  let M := ENNReal.ofReal R₀
  refine ⟨M, ENNReal.ofReal_pos.mpr hR₀,ENNReal.ofReal_ne_top,?_⟩
  intro f v K hv hZero hBound
  have hS : MeasurableSet (Foot O r τ ∩ B) :=
    hFoot.isClosed.measurableSet.inter isOpen_ball.measurableSet
  calc
    _ = ∫⁻ x in Foot O r τ ∩ B, f x ∂volX := by
      change (∫⁻ x in B, f x ∂volX) = _
      rw [← lintegral_indicator isOpen_ball.measurableSet,← lintegral_indicator hS]
      apply lintegral_congr
      intro x
      by_cases hB : x ∈ B
      · rw [indicator_of_mem hB]
        by_cases hx : x ∈ Foot O r τ
        · have hI : x ∈ Foot O r τ ∩ B := ⟨hx,hB⟩
          rw [indicator_of_mem hI]
        · have hI : x ∉ Foot O r τ ∩ B := fun k => hx k.1
          rw [indicator_of_notMem hI,hZero x hx]
      · have hI : x ∉ Foot O r τ ∩ B := fun k => hB k.2
        rw [indicator_of_notMem hB,indicator_of_notMem hI]
    _ = ∫⁻ z in T, ENNReal.ofReal |(D O z).toLinearMap.det| * f (F O z) ∂volX := by
      rw [← hImg]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volX hTM hd hi f
    _ ≤ ∫⁻ z in T, (M*K)*v (read z) ∂volX := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volX) hTM] with z hz
      have hZF : F O z ∈ Foot O r τ := by
        have hh : z ∈ join '' K₀ r τ := Set.image_mono inter_subset_left hz
        exact mem_image_of_mem (F O) hh
      have hDet : ENNReal.ofReal |(D O z).toLinearMap.det| ≤ M := by
        rw [h.det_value z (hTU hz)]
        exact ENNReal.ofReal_le_ofReal ((hR ⟨z,by exact Set.image_mono inter_subset_left hz,rfl⟩).trans
          (le_max_right _ _))
      have hVal := hBound (F O z) hZF
      change f (F O z) ≤ K*v (read (J O (F O z))) at hVal
      rw [h.inverseF z (hTU hz)] at hVal
      exact (mul_le_mul' hDet hVal).trans_eq (mul_assoc _ _ _).symm
    _ = ∫⁻ y in A, (M*K)*v y ∂volW := by
      rw [join_integral_image A hAM]
      simp only [read_join]
    _ ≤ ∫⁻ y in Strip, (M*K)*v y ∂volW :=
      lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl
    _ = _ := by
      unfold Strip
      rw [← Measure.prod_restrict,Measure.restrict_univ,lintegral_const_mul _ hv]

private theorem norm_eq_moment {p : ℝ} (hp : 0 < p) {f : X → ℝ} (hf : Continuous f) :
    lp p f = (physMom p f).toReal ^ (1/p) := by
  change (eLpNorm f (ENNReal.ofReal p) μ).toReal = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hp.le]
  have h (x : X) : ‖f x‖ₑ ^ p = powAbs p (f x) := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le
  simp only [h,physMom]

private theorem norm_bound {p : ℝ} (hp : 0 < p) {f : X → ℝ} (hf : Continuous f)
    {C S : ℝ≥0∞} (hC : C ≠ ⊤) (hS : S ≠ ⊤) (h : physMom p f ≤ C*S) :
    lp p f ≤ C.toReal ^ (1/p) * S.toReal ^ (1/p) := by
  rw [norm_eq_moment hp hf,← Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.toReal_mul]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hC hS) h) (by positivity)

private theorem physical_W2 (O : OMap) (h : CollarFacts O) {r τ p : ℝ}
    (hr : r < 1) (hτ : τ < 1) (hp : 2 < p)
    (hFoot : IsCompact (Foot O r τ)) (hV : Foot O r τ ⊆ V O) :
    ∃ A > (0:ℝ), ∀ L : W → ℝ, ContDiff ℝ ∞ L → tsupport L ⊆ K₀ r τ →
      let u := physical O L;
      slab₂ p L < ⊤ ∧
      lp p u + (∑ i : Fin 4, lp p (dc u i)) + ∑ i : Fin 4, ∑ j : Fin 4, lp p (dc (dc u i) j) ≤
        A * (slab₂ p L).toReal ^ (1/p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K,hKpos,hKfinite,hPoint⟩ := pointwise_jet_bound O h hp0.le hFoot hV
  obtain ⟨M,hMpos,hMfinite,hTransport⟩ := transport_moments O h hr hτ hFoot
  let C := M*K
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hMfinite hKfinite
  have hCp : 0 < C.toReal := ENNReal.toReal_pos (mul_ne_zero hMpos.ne' hKpos.ne') hC
  let c := C.toReal ^ (1/p)
  have hc : 0 < c := Real.rpow_pos_of_pos hCp _
  refine ⟨21*c,mul_pos (by norm_num) hc,?_⟩
  intro L hL hSupport u
  have hLcp : HasCompactSupport L :=
    (rectangle_compact r τ).of_isClosed_subset (isClosed_tsupport _) hSupport
  have hFin := slab_finite p hp0 hL hLcp
  have hu : ContDiff ℝ ∞ u := (physical_smooth_support O h hFoot hV hL hSupport).1
  have hP : Measurable (jetPoint p L) := by
    have h₁ : Measurable (fun x : W => powAbs p (L x) + ∑ i, powAbs p (d L i x)) :=
      ((mpow_meas p).comp hL.continuous.measurable).add
        (Finset.measurable_sum _ (fun i _ => (mpow_meas p).comp (d_smooth hL i).continuous.measurable))
    have h₂ : Measurable (fun x : W => ∑ i, ∑ j, powAbs p (d (d L i) j x)) :=
      Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
        (mpow_meas p).comp (d_smooth (d_smooth hL i) j).continuous.measurable))
    exact h₁.add h₂
  let R := (slab₂ p L).toReal ^ (1/p)
  have hn (a : X → ℝ) (ha : Continuous a)
      (hZero : ∀ x ∉ Foot O r τ, a x = 0)
      (hB : ∀ x ∈ Foot O r τ, powAbs p (a x) ≤ K*jetPoint p L (Q O x)) :
      lp p a ≤ c*R := by
    have hm : physMom p a ≤ C * slab₂ p L := by
      have hz (x : X) (hx : x ∉ Foot O r τ) : powAbs p (a x) = 0 := by
        rw [hZero x hx]
        simp [powAbs,Real.zero_rpow hp0.ne']
      have he := hTransport (fun x => powAbs p (a x)) (jetPoint p L) K hP hz hB
      rw [point_integral p hL] at he
      exact he
    exact norm_bound hp0 ha hC hFin.ne hm
  have h0 : lp p u ≤ c*R :=
    hn u hu.continuous (fun x hx => (physical_jets_zero O h hFoot hSupport hx).1)
      (fun x hx => (hPoint L hL x hx).1)
  have h1 (i : Fin 4) : lp p (dc u i) ≤ c*R := by
    change (eLpNorm (dc u i) (ENNReal.ofReal p) μ).toReal ≤ _
    rw [eLpNorm_congr_ae (within_first_eq hu i)]
    exact hn (pD u i) (pD_smooth hu i).continuous
      (fun x hx => (physical_jets_zero O h hFoot hSupport hx).2.1 i)
      (fun x hx => (hPoint L hL x hx).2.1 i)
  have h2 (i j : Fin 4) : lp p (dc (dc u i) j) ≤ c*R := by
    change (eLpNorm (dc (dc u i) j) (ENNReal.ofReal p) μ).toReal ≤ _
    rw [eLpNorm_congr_ae (within_second_eq hu i j)]
    exact hn (pD (pD u i) j) (pD_smooth (pD_smooth hu i) j).continuous
      (fun x hx => (physical_jets_zero O h hFoot hSupport hx).2.2 i j)
      (fun x hx => (hPoint L hL x hx).2.2 i j)
  refine ⟨hFin,?_⟩
  change lp p u + (∑ i : Fin 4, lp p (dc u i)) + ∑ i : Fin 4, ∑ j : Fin 4, lp p (dc (dc u i) j) ≤
    (21*c)*R
  calc
    _ ≤ c*R + (∑ _ : Fin 4, c*R) + ∑ _ : Fin 4, ∑ _ : Fin 4, c*R :=
      add_le_add (add_le_add h0 (Finset.sum_le_sum (fun i _ => h1 i)))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h2 i j)))
    _ = _ := by simp [nsmul_eq_mul]; ring

run_cmd recordBoundary "ACTUAL_JACOBIAN_AND_SLAB_MOMENTS_GIVE_THE_LITERAL_PHYSICAL_W2_BOUND"


set_option linter.unusedTactic false in
theorem the_same_flat_lift_has_a_smooth_physical_zero_extension_and_the_actual_outward_trace :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let J := fun (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) =>
    tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
  let E3 := EuclideanSpace ℝ (Fin 3);
  let b3 := EuclideanSpace.basisFun (Fin 3) ℝ;
  let X := E3 × ℝ;
  let C := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let m := (volume : Measure E3).prod ((volume : Measure ℝ).restrict (Ioo 0 1));
  let read : E4 → X := fun z =>
    (WithLp.toLp 2 (fun i : Fin 3 => inner ℝ z (b i.castSucc)), t z);
  let e := fun i : Fin 4 => Fin.cases ((0 : E3), (1 : ℝ)) (fun j => (b3 j,0)) i;
  let d := fun (v : X → ℝ) (i : Fin 4) (x : X) => fderiv ℝ v x (e i);
  let dn := fun (v : X → ℝ) (x : X) => fderiv ℝ v x (0,1);
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  ∃ inc : E3 →ₗᵢ[ℝ] E4,
    (∀ i : Fin 3, inc (b3 i) = b i.castSucc) ∧
    let join := fun x : X => inc x.1 + x.2 • b n;
    (∀ x : X, read (join x) = x) ∧
    (∀ z : E4, join (read z) = z) ∧
    MeasurePreserving join ((volume : Measure E3).prod (volume : Measure ℝ))
      (volume : Measure E4) ∧
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (r τ p : ℝ), 0 < r → r < 1 → 0 < τ → τ < 1 → 2 < p →
      let K₀ := (Metric.closedBall (0 : E3) r) ×ˢ Icc (-τ) τ;
      let footprint := F O '' (join '' K₀);
      let N := fun u : E4 → ℝ => (eLpNorm u (ENNReal.ofReal p) μ).toReal;
      let W₂ := fun u : E4 → ℝ => N u + (∑ i : Fin 4, N (dc u i)) +
        ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc u i) j);
      let mom := fun f : X → ℝ => ∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂m;
      let slab₂ := fun v : X → ℝ => mom v + (∑ i : Fin 4, mom (d v i)) +
        ∑ i : Fin 4, ∑ j : Fin 4, mom (d (d v i) j);
      IsCompact footprint ∧ footprint ⊆ V O ∧
      ∃ A > (0 : ℝ), ∀ L : X → ℝ,
        ContDiff ℝ ∞ L → tsupport L ⊆ K₀ → (∀ y : E3, L (y,0) = 0) →
        let u : E4 → ℝ := by
          classical
          exact fun x => if x ∈ V O then L (read (J O x)) else 0;
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ footprint ∧
        (∀ z ∈ U, u (F O z) = L (read z)) ∧
        (∀ x ∈ S, u x = 0 ∧
          (x ∈ V O → fderivWithin ℝ u C x x = -(dn L (read (J O x)))) ∧
          (x ∉ V O → fderivWithin ℝ u C x x = 0)) ∧
        slab₂ L < ⊤ ∧ W₂ u ≤ A * (slab₂ L).toReal ^ (1 / p) := by
  classical
  intro e4 basis normal time tangent collarDomain ball sphere positive theta F0 J0
    e3 basis3 flat closed mu slabVolume read0 e0 d0 dn0 dc0
  obtain ⟨inc0,hInc,_⟩ :=
    OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance.the_literal_spherical_collar_has_original_surface_measure_and_angular_distance
  refine ⟨inc0,hInc,?_⟩
  intro join0
  have he : join0 = join := by
    funext x
    change inc0 x.1+x.2•N = join x
    rw [inc_unique hInc]
    exact (join_model x.1 x.2).symm
  rw [he]
  refine ⟨read_join,join_read,join_measurePreserving,?_⟩
  intro O r τ p hr₀ hr hτ₀ hτ hp K footprint N₀ W₂ mom₀ slab₀
  let hc := collarFacts O
  obtain ⟨hK,hV⟩ := footprint_data O hc hr hτ
  obtain ⟨A,hA,hBound⟩ := physical_W2 O hc hr hτ hp hK hV
  refine ⟨hK,hV,A,hA,?_⟩
  intro L hL hSupport hL0 u
  obtain ⟨hu,hCompact,hS⟩ := physical_smooth_support O hc hK hV hL hSupport
  refine ⟨hu,hCompact,hS,fun z hz => physical_pullback O hc L hz,
    fun x hx => physical_trace O hc hK hV hL hSupport hL0 hu x hx,hBound L hL hSupport⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalLiftExtendsByZeroOnTheSamePhysicalCollar
