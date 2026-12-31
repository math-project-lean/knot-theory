import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindowIndependent
import KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open MeasureTheory
open scoped ENNReal
open private Raw Smooth from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U δ mul_sm star_sm unitarity δ_mul δ_germ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Fam from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
open private osc from
  KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
open private E Frame Frame.G Frame.D Frame.π Frame.unit Frame.inv Frame.pullback
  Window Window.i Window.j Window.π Window.L Window.R Window.W Covers
  Window.pin Window.hpin Window.lm Window.rm from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private lifted from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindowIndependent
open KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions

universe u v

private abbrev Full := (volume : Measure E)
private abbrev U := Metric.ball (0 : E) 1
private abbrev K₁ := Metric.closedBall (0 : E) 1

private structure Cap where
  L : E →L[ℝ] ℝ
  u : E
  hu : ‖u‖ = 1
  norm : ∀ z, L z ≤ ‖z‖
  value : L u = 1

private def Cap.big (a : Cap) := {z : E | ‖z‖ < 3 ∧ 0 < a.L z}
private def Cap.small (a : Cap) := {z : E | ‖z‖ < 1/4 ∧ 0 < a.L z}

private theorem Cap.center (a : Cap) (x : E) (hx : x ∈ a.small) :
    ∃ c : E, Metric.closedBall c 1 ⊆ a.big ∧
      x ∈ Metric.closedBall c 1 ∧ a.u ∈ Metric.closedBall c 1 := by
  obtain ⟨hr,hpos⟩ := hx
  let t := 1 - a.L x / 2
  let c := x + t • a.u
  have ht : 0 ≤ t := by unfold t; linarith [a.norm x]
  have ht₁ : t ≤ 1 := by unfold t; linarith
  have hn : ‖t • a.u‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht,a.hu,mul_one]
  have hcu : ‖c‖ ≤ ‖x‖ + t := (norm_add_le x (t • a.u)).trans_eq (by rw [hn])
  have hcl : 1 < a.L c := by
    unfold c
    rw [map_add,map_smul,a.value,smul_eq_mul,mul_one]
    unfold t
    linarith
  refine ⟨c,?_,?_,?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hL := a.norm (c-z)
    rw [map_sub,norm_sub_rev] at hL
    have hnorm := norm_sub_norm_le z c
    exact ⟨by linarith,by linarith⟩
  · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    dsimp only [c]
    rw [add_sub_cancel_left,hn]
    exact ht₁
  · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    have h : c - a.u = x - (a.L x / 2) • a.u := by
      dsimp only [c,t]
      rw [sub_smul,one_smul]
      abel
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a.L x / 2),a.hu,mul_one]
    linarith [a.norm x]

private theorem translated_cut {D : Set E} (hD : IsOpen D) (c : E)
    (hc : Metric.closedBall c 1 ⊆ D) (F : E → ℍ) (hs : ∀ z ∈ D, ContDiffAt ℝ 1 F z) :
    ∃ H : E → ℍ, ContDiff ℝ 1 H ∧ ∀ z ∈ K₁,
      H z = F (c+z) ∧ fderiv ℝ H z = fderiv ℝ F (c+z) := by
  let t : E → E := fun z => c + z
  have ht : ContDiff ℝ 1 t := contDiff_const.add contDiff_id
  have hopen := hD.preimage ht.continuous
  have htD (z) (hz : z ∈ K₁) : t z ∈ D := by
    apply hc
    simpa only [K₁,Metric.mem_closedBall,dist_eq_norm,sub_zero,t,add_sub_cancel_left] using hz
  have hd : Disjoint (t ⁻¹' D)ᶜ K₁ := disjoint_left.mpr fun z hn hz => hn (htD z hz)
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E) (n := 1)
    hopen.isClosed_compl Metric.isClosed_closedBall hd
  have hχ : ContDiff ℝ 1 (fun z => χ z) := contMDiff_iff_contDiff.mp χ.contMDiff
  let H := fun z => χ z • F (t z)
  refine ⟨H,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : t z ∈ D
    · exact hχ.contDiffAt.smul ((hs _ hz).comp z ht.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℍ))).congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show z ∈ (t ⁻¹' D)ᶜ from hz))] with w hw
      simp [H,hw]
  · intro z hz
    have he : H =ᶠ[𝓝 z] F ∘ t := by
      filter_upwards [h1.filter_mono (nhds_le_nhdsSet hz)] with w hw
      simp [H,hw]
    refine ⟨he.eq_of_nhds,?_⟩
    rw [he.fderiv_eq]
    have hf := ((hs _ (htD z hz)).differentiableAt one_ne_zero).hasFDerivAt
    have ht' : HasFDerivAt t (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_add c
    exact (hf.comp z ht').fderiv

private theorem translated_size {D : Set E} (c : E) (hc : Metric.closedBall c 1 ⊆ D)
    (F H : E → ℍ) (M : Lp ℝ 6 Full)
    (hs : ContDiff ℝ 1 H)
    (he : ∀ z ∈ K₁, H z = F (c+z) ∧ fderiv ℝ H z = fderiv ℝ F (c+z))
    (hM : ∀ᵐ z ∂Full, z ∈ D → ‖fderiv ℝ F z‖ ≤ M z) :
    (eLpNorm (fderiv ℝ H) 6 (Full.restrict U)).toReal ≤ ‖M‖ := by
  let t : E → E := fun z => c + z
  have ht : MeasurePreserving t Full Full := measurePreserving_add_left Full c
  have hb : ∀ᵐ z ∂Full.restrict U, ‖fderiv ℝ H z‖ ≤ (M ∘ t) z := by
    filter_upwards [ae_restrict_mem (μ := Full) (s := U) Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (ht.quasiMeasurePreserving.tendsto_ae.eventually hM)] with z hz hz'
    have hz₁ := Metric.ball_subset_closedBall hz
    rw [(he z hz₁).2]
    apply hz'
    apply hc
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,t,add_sub_cancel_left] using hz₁
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top M).ne ?_
  calc
    _ ≤ eLpNorm (M ∘ t) 6 (Full.restrict U) :=
      eLpNorm_mono_ae_real (hs.continuous_fderiv (by norm_num)).aestronglyMeasurable hb
    _ ≤ eLpNorm (M ∘ t) 6 Full := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable M) ht

private theorem morrey_on_translates :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set E), IsOpen D →
    ∀ (F : E → ℍ) (M : Lp ℝ 6 Full), (∀ z ∈ D, ContDiffAt ℝ 1 F z) →
    (∀ᵐ z ∂Full, z ∈ D → ‖fderiv ℝ F z‖ ≤ M z) →
    ∀ c, Metric.closedBall c 1 ⊆ D →
    ∀ x ∈ Metric.closedBall c 1, ∀ y ∈ Metric.closedBall c 1,
      ‖F x - F y‖ ≤ C * ‖M‖ := by
  obtain ⟨C,hC,h⟩ :=
    the_original_three_ball_controls_the_half_holder_oscillation_by_the_actual_six_norm_of_the_derivative ℍ
  refine ⟨C*2,by positivity,?_⟩
  intro D hD F M hs hM c hc x hx y hy
  obtain ⟨H,hH,he⟩ := translated_cut hD c hc F hs
  have hx' : x - c ∈ K₁ := by
    simpa only [K₁,Metric.mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hy' : y - c ∈ K₁ := by
    simpa only [K₁,Metric.mem_closedBall,dist_eq_norm,sub_zero] using hy
  have hr : Real.sqrt ‖(x-c) - (y-c)‖ ≤ 2 := by
    rw [Real.sqrt_le_iff]
    have hx₁ : ‖x-c‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hy₁ : ‖y-c‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    exact ⟨by norm_num,by linarith [norm_sub_le (x-c) (y-c)]⟩
  have ht := h H hH _ hx' _ hy'
  rw [(he _ hx').1,(he _ hy').1,show c + (x-c) = x by abel,show c + (y-c) = y by abel] at ht
  exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr hC.le)
    (translated_size c hc F H M hH he hM) ENNReal.toReal_nonneg (by positivity))

private theorem morrey_on_caps :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set E), IsOpen D →
    ∀ (F : E → ℍ) (M : Lp ℝ 6 Full), (∀ z ∈ D, ContDiffAt ℝ 1 F z) →
    (∀ᵐ z ∂Full, z ∈ D → ‖fderiv ℝ F z‖ ≤ M z) →
    ∀ (W : Set E), (W ⊆ K₁ ∧ K₁ ⊆ D ∨ ∃ a : Cap, W ⊆ a.small ∧ a.big ⊆ D) →
    ∀ x ∈ W, ∀ y ∈ W, ‖F x - F y‖ ≤ C * ‖M‖ := by
  obtain ⟨C,hC,h⟩ := morrey_on_translates
  refine ⟨2*C,by positivity,?_⟩
  intro D hD F M hs hM W hW x hx y hy
  rcases hW with ⟨hw,hd⟩ | ⟨a,hw,hd⟩
  · exact (h D hD F M hs hM _ hd _ (hw hx) _ (hw hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg))
  · obtain ⟨c,hc,hx',hu⟩ := a.center x (hw hx)
    obtain ⟨d,hd',hy',hv⟩ := a.center y (hw hy)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F a.u) _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add (h D hD F M hs hM c (hc.trans hd) x hx' _ hu)
      (h D hD F M hs hM d (hd'.trans hd) _ hv y hy')

variable {K : Representative} {U₀ : Set (Complement K)}

private def Localized (D₀ : Set E) (proj : E → Complement K) (B : Raw K) (G : E → ℍ) :=
  ∀ x ∈ D₀, ∃ g : Complement K → ℍ,
    G =ᶠ[𝓝 x] g ∘ proj ∧ Smooth g (proj x) ∧ (∀ᶠ q in 𝓝 (proj x), ‖g q‖ = 1) ∧
    ∀ v, δ 0 B g (proj x) v = 0

private theorem localize {B : Raw K} (F : Frame U₀ B) (D₀ : Set E) (hD : IsOpen D₀)
    (proj : E → Complement K) (r : E → E) (hr : ∀ x ∈ D₀, ContinuousAt r x)
    (hm : MapsTo r D₀ (Frame.D F)) (he : ∀ x ∈ D₀, (Frame.π F) (r x) = proj x) :
    Localized D₀ proj B ((Frame.G F) ∘ r) := by
  intro x hx
  obtain ⟨s,hs,hr',hl⟩ := (Frame.inv F) _ (hm hx)
  have hsq : s ((Frame.π F) (r x)) ∈ (Frame.D F) := by
    change (s ∘ (Frame.π F)) (r x) ∈ (Frame.D F)
    rw [hl.eq_of_nhds]
    exact hm hx
  have hg := (Frame.pullback F) s _ hs hsq hr'
  rw [he x hx] at hg
  refine ⟨(Frame.G F) ∘ s,?_,hg⟩
  filter_upwards [hD.mem_nhds hx,(hr x hx).eventually hl] with z hz hsz
  change s ((Frame.π F) (r z)) = r z at hsz
  simp only [comp_apply,← he z hz,hsz]

private theorem ratio (A : Raw K) (F G : Complement K → ℍ) (p : Complement K)
    (hs : Smooth F p) (ht : Smooth G p)
    (hf : ‖F p‖ = 1) (hg : ∀ᶠ q in 𝓝 p, ‖G q‖ = 1) (v : TangentSpace (𝓡 3) p) :
    ‖mvfderiv (𝓡 3) (fun q => F q * star (G q)) p v‖ ≤
      ‖δ 0 A F p v‖ + ‖δ 0 A G p v‖ := by
  let R := fun q => F q * star (G q)
  have hR : Smooth R p := mul_sm hs (star_sm ht)
  have hn : ‖R p‖ = 1 := by simp [R,norm_mul,hf,hg.self_of_nhds]
  have he : (fun q => R q * G q) =ᶠ[𝓝 p] F := by
    filter_upwards [hg] with q hq
    dsimp only [R]
    rw [mul_assoc,(unitarity hq).1,mul_one]
  have hd := δ_germ 0 A he v
  rw [δ_mul 0 0 A hR ht] at hd
  have h0 : δ 0 0 R p v = mvfderiv (𝓡 3) R p v := by simp [δ]
  rw [h0] at hd
  have hz := eq_sub_of_add_eq hd
  calc
    _ = ‖mvfderiv (𝓡 3) R p v * G p‖ := by rw [norm_mul,hg.self_of_nhds,mul_one]
    _ = ‖δ 0 A F p v - R p * δ 0 A G p v‖ := congrArg norm hz
    _ ≤ _ := (norm_sub_le _ _).trans_eq (by rw [norm_mul,hn,one_mul])

private theorem in_frame (A B : Raw K) (L f : Complement K → ℍ) (p : Complement K)
    (hL : Smooth L p) (hf : Smooth f p) (hu : ‖L p‖ = 1)
    (v : TangentSpace (𝓡 3) p) (hd : δ 0 B L p v = 0) :
    ‖δ 0 A (fun q => L q * f q) p v‖ = ‖δ B A f p v‖ := by
  rw [δ_mul 0 B A hL hf,hd,zero_mul,zero_add,norm_mul,hu,one_mul]

private def relative (proj : E → Complement K) (L R : E → ℍ)
    (f g : Complement K → ℍ) (x : E) :=
  (L x * f (proj x)) * star (R x * g (proj x))

private theorem local_derivative (D₀ : Set E) (proj : E → Complement K) (L R : E → ℍ)
    (f g : Complement K → ℍ) (A B C : Raw K)
    (hl : Localized D₀ proj B L) (hr : Localized D₀ proj C R)
    (x : E) (hx : x ∈ D₀) (hπ : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ proj x)
    (hf : Smooth f (proj x) ∧ ‖f (proj x)‖ = 1)
    (hg : Smooth g (proj x) ∧ ∀ᶠ q in 𝓝 (proj x), ‖g q‖ = 1) :
    ContDiffAt ℝ 1 (relative proj L R f g) x ∧ ∀ v : E,
      let w := mfderiv 𝓘(ℝ,E) (𝓡 3) proj x v
      ‖fderiv ℝ (relative proj L R f g) x v‖ ≤
        ‖δ B A f (proj x) w‖ + ‖δ C A g (proj x) w‖ := by
  obtain ⟨a,hea,ha,hua,hda⟩ := hl x hx
  obtain ⟨b,heb,hb,hub,hdb⟩ := hr x hx
  let F := fun q => a q * f q
  let G := fun q => b q * g q
  let H := fun q => F q * star (G q)
  have hF : Smooth F (proj x) := mul_sm ha hf.1
  have hG : Smooth G (proj x) := mul_sm hb hg.1
  have hH : Smooth H (proj x) := mul_sm hF (star_sm hG)
  have he : relative proj L R f g =ᶠ[𝓝 x] H ∘ proj := by
    filter_upwards [hea,heb] with y hy hz
    simp only [relative,H,F,G,hy,hz,comp_apply]
  have hu : ‖F (proj x)‖ = 1 := by simp [F,norm_mul,hua.self_of_nhds,hf.2]
  have hv : ∀ᶠ q in 𝓝 (proj x), ‖G q‖ = 1 := by
    filter_upwards [hub,hg.2] with q hu' hv'
    simp only [G,norm_mul,hu',hv',one_mul]
  refine ⟨((contMDiffAt_iff_contDiffAt.mp (hH.comp x hπ)).of_le (by simp)).congr_of_eventuallyEq he,?_⟩
  intro v w
  have hd := mvfderiv_comp_apply x (hH.mdifferentiableAt (by simp))
    (hπ.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at hd
  change fderiv ℝ (H ∘ proj) x v = mvfderiv (𝓡 3) H (proj x) w at hd
  rw [he.fderiv_eq,hd]
  have ht := ratio A F G _ hF hG hu hv w
  dsimp only [F,G] at ht
  rw [in_frame A B a f _ ha hf.1 hua.self_of_nhds w (hda w),
    in_frame A C b g _ hb hg.1 hub.self_of_nhds w (hdb w)] at ht
  exact ht

private theorem move (a b c d u v w z : ℍ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖u * star v - star a * c * (w * star z) * star (star b * d)‖ =
    ‖a * u * star (b * v) - c * w * star (d * z)‖ := by
  let N := u * star v - star a * c * (w * star z) * star (star b * d)
  have h : a * N * star b = a * u * star (b * v) - c * w * star (d * z) := by
    calc
      _ = a * u * star (b * v) - (a * star a) * c * w * star z * star d * (b * star b) := by
        simp only [N,mul_sub,sub_mul,star_mul,star_star,mul_assoc]
      _ = _ := by simp only [(unitarity ha).2,(unitarity hb).2,one_mul,mul_one,star_mul,mul_assoc]
  rw [← h,norm_mul,norm_mul,norm_star,ha,hb,one_mul,mul_one]

variable {I : Type u} {S : Type v} [Fintype I] {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}

private def first (w : Window F) := (Frame.G (F (Window.i w))) ∘ (Window.L w)
private def second (w : Window F) := (Frame.G (F (Window.j w))) ∘ (Window.R w)
private def rel (w : Window F) (g : Fam K I) :=
  relative (Window.π w) (first w) (second w) (g (Window.i w)) (g (Window.j w))

private theorem oscillation_eq (w : S → Window F) (hc : Covers w) (g : Fam K I)
    (s : S) (x : E) (hx : x ∈ (Window.W (w s))) :
    osc (lifted w hc) g ⟨s,x,hx⟩ =
      ‖rel (w s) g x - rel (w s) g (Window.pin (w s))‖ := by
  let v := w s
  exact move (first v x) (second v x) (first v (Window.pin v)) (second v (Window.pin v))
    (g (Window.i v) ((Window.π v) x)) (g (Window.j v) ((Window.π v) x)) (g (Window.i v) ((Window.π v) (Window.pin v))) (g (Window.j v) ((Window.π v) (Window.pin v)))
    ((Frame.unit (F (Window.i v))) _ ((Window.lm v) hx)) ((Frame.unit (F (Window.j v))) _ ((Window.rm v) hx))

private structure Room (w : Window F) where
  D₀ : Set E
  op : IsOpen D₀
  size : (Window.W w) ⊆ K₁ ∧ K₁ ⊆ D₀ ∨ ∃ a : Cap, (Window.W w) ⊆ a.small ∧ a.big ⊆ D₀
  projection : ∀ x ∈ D₀, ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ (Window.π w) x
  left : Localized D₀ (Window.π w) (B (Window.i w)) (first w)
  right : Localized D₀ (Window.π w) (B (Window.j w)) (second w)

private structure Rows (w : Window F) (d : Room w) (A : Raw K) (g : Fam K I)
    (M : Lp ℝ 6 Full) : Prop where
  units : ∀ x ∈ d.D₀, (Smooth (g (Window.i w)) ((Window.π w) x) ∧ ‖g (Window.i w) ((Window.π w) x)‖ = 1) ∧
    (Smooth (g (Window.j w)) ((Window.π w) x) ∧ ∀ᶠ q in 𝓝 ((Window.π w) x), ‖g (Window.j w) q‖ = 1)
  estimate : ∀ᵐ x ∂Full, x ∈ d.D₀ → 0 ≤ M x ∧ ∀ v : E,
    let u := mfderiv 𝓘(ℝ,E) (𝓡 3) (Window.π w) x v
    ‖δ (B (Window.i w)) A (g (Window.i w)) ((Window.π w) x) u‖ + ‖δ (B (Window.j w)) A (g (Window.j w)) ((Window.π w) x) u‖ ≤ M x * ‖v‖

private theorem morrey (w : S → Window F) (hc : Covers w) (d : ∀ s, Room (w s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Raw K) (g : Fam K I) (r : ℝ),
    (∀ s, ∃ M : Lp ℝ 6 Full, Rows (w s) (d s) A g M ∧ ‖M‖ ≤ r) →
    ∀ t, osc (lifted w hc) g t ≤ C * r := by
  obtain ⟨C,hC,hM⟩ := morrey_on_caps
  refine ⟨C,hC,?_⟩
  rintro A g r hr ⟨s,x,hx⟩
  obtain ⟨M,hrow,hn⟩ := hr s
  have hlocal (z) (hz : z ∈ (d s).D₀) :=
    local_derivative _ _ _ _ (g (Window.i (w s))) (g (Window.j (w s))) A _ _ (d s).left (d s).right z hz
      ((d s).projection z hz) (hrow.units z hz).1 (hrow.units z hz).2
  have hb : ∀ᵐ z ∂Full, z ∈ (d s).D₀ → ‖fderiv ℝ (rel (w s) g) z‖ ≤ M z := by
    filter_upwards [hrow.estimate] with z hz
    intro h
    exact ContinuousLinearMap.opNorm_le_bound _ (hz h).1 fun v =>
      ((hlocal z h).2 v).trans ((hz h).2 v)
  rw [oscillation_eq w hc g s x hx]
  exact (hM _ (d s).op _ M (fun z hz => (hlocal z hz).1) hb _ (d s).size
    x hx _ (Window.hpin (w s))).trans (mul_le_mul_of_nonneg_left hn hC.le)

theorem morrey_lifted :
    ∀ {K : Representative} {I : Type u} {S : Type v} [Fintype I]
      {P : Partition K I} {B : I → Raw K} {F : ∀ i, Frame (Partition.U P i) (B i)}
      (w : S → Window F) (hc : Covers w) (D₀ : S → Set E),
    (∀ s, IsOpen (D₀ s)) →
    (∀ s, (Window.W (w s) ⊆ Metric.closedBall (0 : E) 1 ∧
      Metric.closedBall (0 : E) 1 ⊆ D₀ s) ∨
      ∃ (l : E →L[ℝ] ℝ) (u : E), ‖u‖ = 1 ∧ (∀ z, l z ≤ ‖z‖) ∧ l u = 1 ∧
        Window.W (w s) ⊆ {z : E | ‖z‖ < 1/4 ∧ 0 < l z} ∧
        {z : E | ‖z‖ < 3 ∧ 0 < l z} ⊆ D₀ s) →
    (∀ s x, x ∈ D₀ s → ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ (Window.π (w s)) x) →
    (∀ s x, x ∈ D₀ s → ∃ a : Complement K → ℍ,
      Frame.G (F (Window.i (w s))) ∘ Window.L (w s) =ᶠ[𝓝 x] a ∘ Window.π (w s) ∧
      Smooth a (Window.π (w s) x) ∧ (∀ᶠ q in 𝓝 (Window.π (w s) x), ‖a q‖ = 1) ∧
      ∀ v, δ 0 (B (Window.i (w s))) a (Window.π (w s) x) v = 0) →
    (∀ s x, x ∈ D₀ s → ∃ a : Complement K → ℍ,
      Frame.G (F (Window.j (w s))) ∘ Window.R (w s) =ᶠ[𝓝 x] a ∘ Window.π (w s) ∧
      Smooth a (Window.π (w s) x) ∧ (∀ᶠ q in 𝓝 (Window.π (w s) x), ‖a q‖ = 1) ∧
      ∀ v, δ 0 (B (Window.j (w s))) a (Window.π (w s) x) v = 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Raw K) (g : Fam K I) (r : ℝ),
    (∀ s, ∃ M : Lp ℝ 6 (volume : Measure E),
      (∀ x ∈ D₀ s,
        (Smooth (g (Window.i (w s))) (Window.π (w s) x) ∧
          ‖g (Window.i (w s)) (Window.π (w s) x)‖ = 1) ∧
        (Smooth (g (Window.j (w s))) (Window.π (w s) x) ∧
          ∀ᶠ q in 𝓝 (Window.π (w s) x), ‖g (Window.j (w s)) q‖ = 1)) ∧
      (∀ᵐ x ∂(volume : Measure E), x ∈ D₀ s → 0 ≤ M x ∧ ∀ v : E,
        let u := mfderiv 𝓘(ℝ,E) (𝓡 3) (Window.π (w s)) x v
        ‖δ (B (Window.i (w s))) A (g (Window.i (w s))) (Window.π (w s) x) u‖ +
        ‖δ (B (Window.j (w s))) A (g (Window.j (w s))) (Window.π (w s) x) u‖ ≤ M x * ‖v‖) ∧
      ‖M‖ ≤ r) →
    ∀ t, osc (lifted w hc) g t ≤ C * r := by
  intro K I S _ P B F w hc D₀ ho hs hp hl hr
  have hsize (s : S) : Window.W (w s) ⊆ K₁ ∧ K₁ ⊆ D₀ s ∨
      ∃ a : Cap, Window.W (w s) ⊆ a.small ∧ a.big ⊆ D₀ s := by
    rcases hs s with h | ⟨l,u,hu,hn,hv,hx,hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨l,u,hu,hn,hv⟩,hx,hy⟩
  let d : ∀ s, Room (w s) := fun s => ⟨D₀ s,ho s,hsize s,hp s,hl s,hr s⟩
  obtain ⟨C,hC,h⟩ := morrey w hc d
  refine ⟨C,hC,?_⟩
  intro A g r hrows
  apply h A g r
  intro s
  obtain ⟨M,hunit,hest,hM⟩ := hrows s
  exact ⟨M,⟨hunit,hest⟩,hM⟩

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} {S : Type v} [Fintype I]
      {P : Partition K I} {B : I → Raw K} {F : ∀ i, Frame (Partition.U P i) (B i)}
      (w : S → Window F) (hc : Covers w) (D₀ : S → Set E),
    (∀ s, IsOpen (D₀ s)) →
    (∀ s, (Window.W (w s) ⊆ Metric.closedBall (0 : E) 1 ∧
      Metric.closedBall (0 : E) 1 ⊆ D₀ s) ∨
      ∃ (l : E →L[ℝ] ℝ) (u : E), ‖u‖ = 1 ∧ (∀ z, l z ≤ ‖z‖) ∧ l u = 1 ∧
        Window.W (w s) ⊆ {z : E | ‖z‖ < 1/4 ∧ 0 < l z} ∧
        {z : E | ‖z‖ < 3 ∧ 0 < l z} ⊆ D₀ s) →
    (∀ s x, x ∈ D₀ s → ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ (Window.π (w s)) x) →
    (∀ s x, x ∈ D₀ s → ∃ a : Complement K → ℍ,
      Frame.G (F (Window.i (w s))) ∘ Window.L (w s) =ᶠ[𝓝 x] a ∘ Window.π (w s) ∧
      Smooth a (Window.π (w s) x) ∧ (∀ᶠ q in 𝓝 (Window.π (w s) x), ‖a q‖ = 1) ∧
      ∀ v, δ 0 (B (Window.i (w s))) a (Window.π (w s) x) v = 0) →
    (∀ s x, x ∈ D₀ s → ∃ a : Complement K → ℍ,
      Frame.G (F (Window.j (w s))) ∘ Window.R (w s) =ᶠ[𝓝 x] a ∘ Window.π (w s) ∧
      Smooth a (Window.π (w s) x) ∧ (∀ᶠ q in 𝓝 (Window.π (w s) x), ‖a q‖ = 1) ∧
      ∀ v, δ 0 (B (Window.j (w s))) a (Window.π (w s) x) v = 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Raw K) (g : Fam K I) (r : ℝ),
    (∀ s, ∃ M : Lp ℝ 6 (volume : Measure E),
      (∀ x ∈ D₀ s,
        (Smooth (g (Window.i (w s))) (Window.π (w s) x) ∧
          ‖g (Window.i (w s)) (Window.π (w s) x)‖ = 1) ∧
        (Smooth (g (Window.j (w s))) (Window.π (w s) x) ∧
          ∀ᶠ q in 𝓝 (Window.π (w s) x), ‖g (Window.j (w s)) q‖ = 1)) ∧
      (∀ᵐ x ∂(volume : Measure E), x ∈ D₀ s → 0 ≤ M x ∧ ∀ v : E,
        let u := mfderiv 𝓘(ℝ,E) (𝓡 3) (Window.π (w s)) x v
        ‖δ (B (Window.i (w s))) A (g (Window.i (w s))) (Window.π (w s) x) u‖ +
        ‖δ (B (Window.j (w s))) A (g (Window.j (w s))) (Window.π (w s) x) u‖ ≤ M x * ‖v‖) ∧
      ‖M‖ ≤ r) →
    ∀ t, osc (lifted w hc) g t ≤ C * r := morrey_lifted.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
