import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars
import KnotHolonomy.ProofExecution20261113.OriginalFlatNormalLiftStaysInsideTheSamePhysicalCollar
import KnotHolonomy.ProofExecution20261113.OriginalNormalLiftExtendsByZeroOnTheSamePhysicalCollar

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsAssembledPhysicalBesovNormalLift

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1060:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0013801ab246_B1060_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1060" then
    IO.FS.withFile "B1060_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function
private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev W := Y × ℝ
private abbrev I := Bool × Fin 4
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Inc := Y →ₗᵢ[ℝ] X
private abbrev b := S4StereographicMetric.basis
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev n : Fin 4 := 3
private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev B : Set X := ball 0 1
private abbrev C : Set X := closedBall 0 1
private abbrev S : Set X := sphere 0 1
private abbrev D₃ : Set Y := ball 0 1
private abbrev r₀ : ℝ := 31 / 32
private abbrev r₁ : ℝ := 63 / 64
private abbrev τ : ℝ := 1 / 4
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure ↥S := (volume : Measure X).toSphere
private abbrev V (O : OMap) : Set X := {x | 0 < inner ℝ x (O (b n))}
private abbrev θ (O : OMap) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev J (O : OMap) (x : X) :=
  tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n
private abbrev read (z : X) : W :=
  (WithLp.toLp 2 (fun i : Fin 3 => inner ℝ z (b i.castSucc)), t z)
private abbrev join (inc : Inc) (w : W) := inc w.1 + w.2 • b n
private abbrev K : Set W := closedBall (0 : Y) r₁ ×ˢ Icc (-τ) τ
private abbrev foot (inc : Inc) (O : OMap) : Set X := F O '' (join inc '' K)
private abbrev annulus : Set X := {x | (3/4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5/4}
private abbrev pole (j : I) : X := if j.1 then b j.2 else -(b j.2)
private abbrev bump (j : I) (x : X) := Real.smoothTransition (4 * (inner ℝ x (pole j) - 1/4))
private abbrev total (x : X) := ∑ j : I, bump j x
private abbrev partition (j : I) (x : X) := bump j x / (total x + (1 - Real.smoothTransition (total x)))

private theorem sameInc {e₁ e₂ : Inc}
    (h₁ : ∀ i : Fin 3, e₁ (b3 i) = b i.castSucc)
    (h₂ : ∀ i : Fin 3, e₂ (b3 i) = b i.castSucc) : e₁ = e₂ := by
  have h : e₁.toLinearMap = e₂.toLinearMap :=
    b3.toBasis.ext (fun i => (h₁ i).trans (h₂ i).symm)
  exact LinearIsometry.ext (fun x => LinearMap.congr_fun h x)

private theorem join_t {inc : Inc} (hr : ∀ w, read (join inc w) = w) (w : W) :
    t (join inc w) = w.2 := congrArg Prod.snd (hr w)

private theorem join_tang {inc : Inc} (hr : ∀ w, read (join inc w) = w) (w : W) :
    tang (join inc w) = inc w.1 := by
  rw [show tang (join inc w) = join inc w - t (join inc w) • b n from rfl, join_t hr w]
  exact add_sub_cancel_right _ _

private theorem inc_inside {inc : Inc} (hr : ∀ w, read (join inc w) = w)
    {y : Y} (hy : y ∈ D₃) : inc y ∈ U ∧ t (inc y) = 0 := by
  have hj : join inc (y,0) = inc y := by simp only [join, zero_smul, add_zero]
  have ht : t (inc y) = 0 := (congrArg t hj).symm.trans (join_t hr (y,0))
  have hq : tang (inc y) = inc y :=
    (congrArg tang hj).symm.trans (join_tang hr (y,0))
  refine ⟨⟨?_, ht.symm ▸ zero_lt_one⟩, ht⟩
  rw [hq, inc.norm_map]
  exact mem_ball_zero_iff.mp hy

private structure Collar (O : OMap) : Prop where
  smoothF : ContDiffOn ℝ ∞ (F O) U
  mapJ : MapsTo (J O) (V O) U
  inverseJ : ∀ x ∈ V O, F O (J O x) = x
  normF : ∀ z ∈ U, ‖F O z‖ = 1 - t z
  sphere_iff : ∀ z ∈ U, F O z ∈ S ↔ t z = 0

private theorem collar (O : OMap) : Collar O := by
  obtain ⟨_, _, hO, _⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  obtain ⟨_, hF, _, _, hmJ, _, hJ, hD, _⟩ := hO O
  exact ⟨hF,hmJ,hJ,fun z hz => (hD z hz).2.1,fun z hz => (hD z hz).2.2.2.1⟩

private theorem actual_normal_chart {inc : Inc} (hr : ∀ w, read (join inc w) = w)
    (hj : ∀ z, join inc (read z) = z) (O : OMap) {x : X}
    (hx : x ∈ S) (hv : x ∈ V O) :
    (read (J O x)).1 ∈ D₃ ∧ (read (J O x)).2 = 0 ∧
      θ O (inc (read (J O x)).1) = x := by
  let z := J O x
  let w := read z
  have hz : z ∈ U := (collar O).mapJ hv
  have hF : F O z = x := (collar O).inverseJ x hv
  have ht : t z = 0 := ((collar O).sphere_iff z hz).mp (hF.symm ▸ hx)
  have hw : w.2 = 0 := ht
  have he : join inc w = z := hj z
  have hit : tang z = inc w.1 :=
    (congrArg tang he).symm.trans (join_tang hr w)
  have hi : inc w.1 = z := by simpa only [join,hw,zero_smul,add_zero] using he
  refine ⟨mem_ball_zero_iff.mpr ?_,hw,?_⟩
  · have hn := hz.1
    rw [hit, inc.norm_map] at hn
    exact hn
  · have hθ : F O z = θ O z := by simp only [F,ht,sub_zero,one_smul]
    exact (congrArg (θ O) hi).trans (hθ.symm.trans hF)

private theorem foot_in_annulus {inc : Inc} (hr : ∀ w, read (join inc w) = w)
    (O : OMap) : foot inc O ⊆ annulus := by
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨hy,ha,hb⟩ := hw
  have ht := join_t hr w
  have hz : join inc w ∈ U := by
    refine ⟨?_,?_⟩
    · rw [join_tang hr w, inc.norm_map]
      exact (mem_closedBall_zero_iff.mp hy).trans_lt (by norm_num [r₁])
    · rw [ht]
      exact hb.trans_lt (by norm_num [τ])
  change (3/4 : ℝ) ≤ ‖F O (join inc w)‖ ∧ ‖F O (join inc w)‖ ≤ 5/4
  rw [(collar O).normF _ hz,ht]
  change -(1/4 : ℝ) ≤ w.2 at ha
  change w.2 ≤ (1/4 : ℝ) at hb
  exact ⟨by linarith only [hb],by linarith only [ha]⟩

private theorem annulus_closed : IsClosed annulus :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem annulus_compact : IsCompact annulus :=
  (isCompact_closedBall (0 : X) (5/4)).of_isClosed_subset annulus_closed
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

run_cmd recordBoundary "SAME_B954_CHART_AND_B1057_READ_LOCATE_THE_ORIGINAL_BOUNDARY_AND_CLOSED_ANNULUS"


private abbrev dc (u : X → ℝ) (i : Fin 4) (x : X) :=
  fderivWithin ℝ u C x (b i)
private abbrev pd (u : X → ℝ) (i : Fin 4) (x : X) :=
  fderiv ℝ u x (b i)
private abbrev lp (p : ℝ) (f : X → ℝ) := (eLpNorm f (ENNReal.ofReal p) μ).toReal
private abbrev W₂ (p : ℝ) (u : X → ℝ) :=
  lp p u + (∑ i : Fin 4, lp p (dc u i)) + ∑ i : Fin 4, ∑ j : Fin 4, lp p (dc (dc u i) j)
private abbrev G₂ (p : ℝ) (u : X → ℝ) :=
  lp p u + (∑ i : Fin 4, lp p (pd u i)) + ∑ i : Fin 4, ∑ j : Fin 4, lp p (pd (pd u i) j)

private theorem closedBall_unique : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall (0:X) one_ne_zero]
  exact ⟨0, by simp⟩

private theorem within_value {u : X → ℝ} (hu : ContDiff ℝ ∞ u) {x : X} (hx : x ∈ C) :
    fderivWithin ℝ u C x = fderiv ℝ u x :=
  (hu.differentiable (by simp) x).fderivWithin (closedBall_unique x hx)

private theorem within_first {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    dc u i =ᵐ[μ] pd u i := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) isOpen_ball.measurableSet] with x hx
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) (within_value hu (ball_subset_closedBall hx))

private theorem within_second {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 4) :
    dc (dc u i) j =ᵐ[μ] pd (pd u i) j := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) isOpen_ball.measurableSet] with x hx
  have he : dc u i =ᶠ[𝓝 x] pd u i := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) (within_value hu (ball_subset_closedBall hy))
  have hn : C ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b j))
    ((fderivWithin_of_mem_nhds (f := dc u i) hn).trans he.fderiv_eq)

private theorem same_norm {f g : X → ℝ} (p : ℝ) (h : f =ᵐ[μ] g) : lp p f = lp p g :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private theorem W₂_global (p : ℝ) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) : W₂ p u = G₂ p u := by
  simp only [W₂,G₂,same_norm p (within_first hu _),same_norm p (within_second hu _ _)]

private theorem pd_smooth {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (pd u i) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

private theorem pd_sum {u : I → X → ℝ} (hu : ∀ a, ContDiff ℝ ∞ (u a)) (v : X) (x : X) :
    fderiv ℝ (fun z => ∑ a, u a z) x v = ∑ a, fderiv ℝ (u a) x v := by
  have h : fderiv ℝ (fun z => ∑ a, u a z) x =
      ∑ a, fderiv ℝ (u a) x :=
    fderiv_fun_sum (A := u) (u := Finset.univ) (fun a _ => (hu a).differentiable (by simp) x)
  exact (congrArg (fun L : X →L[ℝ] ℝ => L v) h).trans (by simp only [sum_apply])

private theorem norm_sum (p : ℝ) (hp : 2 < p) {f : I → X → ℝ}
    (h₁ : ∀ a, Continuous (f a)) (h₂ : ∀ a, HasCompactSupport (f a)) :
    lp p (fun x => ∑ a, f a x) ≤ ∑ a, lp p (f a) := by
  have hm (a : I) : MemLp (f a) (ENNReal.ofReal p) μ :=
    (h₁ a).memLp_of_hasCompactSupport (h₂ a)
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : (fun x => ∑ a, f a x) = ∑ a, f a := funext (fun x => (Finset.sum_apply x _ _).symm)
  have h₃ : eLpNorm (∑ a, f a) (ENNReal.ofReal p) μ ≤
      ∑ a, eLpNorm (f a) (ENNReal.ofReal p) μ :=
    eLpNorm_sum_le (s := Finset.univ) hp'
  have hfin : (∑ a, eLpNorm (f a) (ENNReal.ofReal p) μ) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun a _ => (hm a).eLpNorm_lt_top)
  have h₄ := ENNReal.toReal_mono hfin.ne h₃
  rw [ENNReal.toReal_sum (fun a _ => (hm a).eLpNorm_ne_top)] at h₄
  simpa only [lp,hsum] using h₄

private theorem sum_smooth {u : I → X → ℝ} (hu : ∀ a, ContDiff ℝ ∞ (u a)) :
    ContDiff ℝ ∞ (fun x => ∑ a, u a x) :=
  ContDiff.sum (fun a _ => hu a)

private theorem sum_annulus {u : I → X → ℝ} (h : ∀ a, tsupport (u a) ⊆ annulus) :
    tsupport (fun x => ∑ a, u a x) ⊆ annulus := by
  apply closure_minimal _ annulus_closed
  intro x hx
  by_contra hx'
  have hzero (a : I) : u a x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hx' (h a hmem))
  exact hx (by simp only [hzero,Finset.sum_const_zero])

private theorem W₂_sum (p : ℝ) (hp : 2 < p) {u : I → X → ℝ}
    (hu : ∀ a, ContDiff ℝ ∞ (u a)) (hc : ∀ a, HasCompactSupport (u a)) :
    W₂ p (fun x => ∑ a, u a x) ≤ ∑ a, W₂ p (u a) := by
  have hs : ∀ i, pd (fun x => ∑ a, u a x) i = (fun x => ∑ a, pd (u a) i x) :=
    fun i => funext (pd_sum hu (b i))
  have hs₂ : ∀ i j, pd (pd (fun x => ∑ a, u a x) i) j =
      (fun x => ∑ a, pd (pd (u a) i) j x) := by
    intro i j
    rw [hs i]
    exact funext (pd_sum (fun a => pd_smooth (hu a) i) (b j))
  have h0 := norm_sum p hp (fun a => (hu a).continuous) hc
  have h1 (i : Fin 4) : lp p (pd (fun x => ∑ a, u a x) i) ≤ ∑ a, lp p (pd (u a) i) := by
    rw [hs i]
    exact norm_sum p hp (fun a => (pd_smooth (hu a) i).continuous) (fun a => HasCompactSupport.fderiv_apply ℝ (hc a) (b i))
  have h2 (i j : Fin 4) :
      lp p (pd (pd (fun x => ∑ a, u a x) i) j) ≤ ∑ a, lp p (pd (pd (u a) i) j) := by
    rw [hs₂ i j]
    exact norm_sum p hp (fun a => (pd_smooth (pd_smooth (hu a) i) j).continuous)
      (fun a => HasCompactSupport.fderiv_apply ℝ (HasCompactSupport.fderiv_apply ℝ (hc a) (b i)) (b j))
  rw [W₂_global p (sum_smooth hu)]
  simp_rw [W₂_global p (hu _)]
  unfold G₂
  refine (add_le_add (add_le_add h0 (Finset.sum_le_sum (fun i _ => h1 i)))
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h2 i j)))).trans_eq ?_
  have hs₁ : (∑ i : Fin 4, ∑ a : I, lp p (pd (u a) i)) =
      ∑ a : I, ∑ i : Fin 4, lp p (pd (u a) i) := Finset.sum_comm
  have hs₃ : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : I, lp p (pd (pd (u a) i) j)) =
      ∑ a : I, ∑ i : Fin 4, ∑ j : Fin 4, lp p (pd (pd (u a) i) j) := by
    calc
      _ = ∑ i : Fin 4, ∑ a : I, ∑ j : Fin 4, lp p (pd (pd (u a) i) j) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,hs₁,hs₃]

run_cmd recordBoundary "FINITE_MINKOWSKI_FOR_THE_LITERAL_WITHIN_WEAK_JET_NORMS"


private abbrev surfNorm (p : ℝ) (g : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x : ↥S, ENNReal.ofReal (|g (x : X)| ^ p) ∂σ) +
  ∫⁻ q : ↥S × ↥S, ENNReal.ofReal (|g (q.2 : X) - g (q.1 : X)| ^ p /
    (Real.arccos (inner ℝ (q.1 : X) (q.2 : X))) ^ (p+2)) ∂(σ.prod σ)

private abbrev flatNorm (p : ℝ) (h : Y → ℝ) : ℝ≥0∞ :=
  (∫⁻ y : Y, ENNReal.ofReal (|h y| ^ p)) +
  ∫⁻ a : Y × Y, ENNReal.ofReal (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2))
    ∂((volume : Measure Y).prod volume)

private abbrev dTime (L : W → ℝ) (w : W) := fderiv ℝ L w (0,1)
private abbrev d (L : W → ℝ) (i : Fin 4) (w : W) :=
  fderiv ℝ L w (Fin.cases ((0 : Y),(1 : ℝ)) (fun j => (b3 j,0)) i)
private abbrev mom (p : ℝ) (f : W → ℝ) : ℝ≥0∞ :=
  ∫⁻ w : W, ENNReal.ofReal (|f w| ^ p) ∂((volume : Measure Y).prod ((volume : Measure ℝ).restrict (Ioo 0 1)))
private abbrev slab (p : ℝ) (L : W → ℝ) : ℝ≥0∞ :=
  mom p L + (∑ i : Fin 4, mom p (d L i)) + ∑ i : Fin 4, ∑ j : Fin 4, mom p (d (d L i) j)

private theorem localize_same (p : ℝ) (hp : 2 < p) (inc : Inc)
    (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (hr : ∀ w, read (join inc w) = w) (O : OMap) (χ : Y → ℝ) (k : NNReal)
    (hχ : ContDiff ℝ ∞ χ) (hLip : LipschitzWith k χ) (hRange : ∀ y, χ y ∈ Icc (0:ℝ) 1)
    (hSupp : tsupport χ ⊆ closedBall 0 r₀) :
    ∃ A > (0:ℝ), ∀ g : X → ℝ, ContDiff ℝ ∞ g →
      ∃ h : Y → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ closedBall 0 r₀ ∧
        flatNorm p h ≤ ENNReal.ofReal A * surfNorm p g ∧
        ∀ y : ↥D₃, h y = χ y * g (θ O (inc y)) := by
  classical
  obtain ⟨inc',hi',hLocate⟩ :=
    OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput.the_original_spherical_boundary_data_has_its_same_localized_flat_Besov_norm
  have hInc : inc' = inc := sameInc hi' hi
  subst inc'
  obtain ⟨s,hs,_,_,_,hUpper⟩ := hLocate O
  obtain ⟨A,hA,hBound⟩ := hUpper p r₀ r₁ hp (by norm_num [r₀]) (by norm_num [r₀,r₁])
    (by norm_num [r₁]) k
  refine ⟨A,hA,?_⟩
  intro g hg
  let gS : ↥S → ℝ := fun x => g (x : X)
  have hgS : Measurable gS := hg.continuous.measurable.comp measurable_subtype_coe
  let chartValue : Y → ℝ := fun y => if hy : y ∈ D₃ then gS (s ⟨y,hy⟩) else 0
  let h : Y → ℝ := fun y => χ y * chartValue y
  obtain ⟨_,_,hEst,hSmooth⟩ := hBound χ hχ hLip hRange hSupp gS hgS
  have hVal (y : Y) (hy : y ∈ D₃) : chartValue y = g (θ O (inc y)) := by
    simp only [chartValue,dite_eq_left hy,gS,hs]
  have hf : ContDiffOn ℝ ∞ (F O ∘ inc) D₃ :=
    (collar O).smoothF.comp inc.toContinuousLinearMap.contDiff.contDiffOn
      (fun _ hy => (inc_inside hr hy).1)
  have hchart : ContDiffOn ℝ ∞ chartValue D₃ := by
    apply (hg.comp_contDiffOn hf).congr
    intro y hy
    have ht := (inc_inside hr hy).2
    rw [hVal y hy]
    simp only [Function.comp_apply,F,ht,sub_zero,one_smul]
  have hts : tsupport h ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    exact hy (show h y = 0 by simp only [h,image_eq_zero_of_notMem_tsupport hn,zero_mul])
  refine ⟨h,hSmooth hchart,hts.trans hSupp,hEst,?_⟩
  intro y
  exact congrArg (fun a : ℝ => χ (y : Y) * a) (hVal y y.property)

private theorem flat_supplier (p : ℝ) (hp : 2 < p) :
    ∃ A > (0:ℝ), ∀ h : Y → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ closedBall 0 r₀ →
      ∃ L : W → ℝ, ContDiff ℝ ∞ L ∧ tsupport L ⊆ K ∧
        (∀ y : Y, L (y,0) = 0 ∧ -(dTime L (y,0)) = h y) ∧
        slab p L ≤ ENNReal.ofReal A * flatNorm p h := by
  obtain ⟨ε,ψ,η,A,_,hε,hr,_,_,_,_,_,_,hA,hBuild⟩ :=
    OriginalFlatNormalLiftStaysInsideTheSamePhysicalCollar.the_original_mollified_lift_has_small_collar_support_and_its_same_boundary_and_normal_trace
      p hp r₀ r₁ (by norm_num [r₀]) (by norm_num [r₀,r₁]) (by norm_num [r₁])
  refine ⟨A,hA,?_⟩
  intro h hh hhs
  let L : W → ℝ := fun w => -(ψ w.2 * w.2) * (∫ z : Y, η z * h (w.1 - w.2 • z))
  obtain ⟨hL,_,hSupp,hTrace,_,hEst⟩ := hBuild h hh hhs
  refine ⟨L,hL,hSupp.trans ?_,hTrace,hEst⟩
  intro w hw
  have hNeg : -τ ≤ -(2*ε) := neg_le_neg hε
  exact ⟨closedBall_subset_closedBall hr.le hw.1,⟨hNeg.trans hw.2.1,hw.2.2.trans hε⟩⟩

private structure LiftRead (p : ℝ) (inc : Inc) (O : OMap) (A : ℝ)
    (L : W → ℝ) (u : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  support : tsupport u ⊆ foot inc O
  boundary : ∀ x ∈ S, u x = 0 ∧
    (x ∈ V O → fderivWithin ℝ u C x x = -(dTime L (read (J O x)))) ∧
    (x ∉ V O → fderivWithin ℝ u C x x = 0)
  bound : W₂ p u ≤ A * (slab p L).toReal ^ (1/p)

private theorem physical_supplier (p : ℝ) (hp : 2 < p) :
    ∃ inc : Inc, (∀ i : Fin 3, inc (b3 i) = b i.castSucc) ∧
      (∀ w, read (join inc w) = w) ∧ (∀ z, join inc (read z) = z) ∧
      ∀ O : OMap, ∃ A > (0:ℝ), ∀ L : W → ℝ, ContDiff ℝ ∞ L → tsupport L ⊆ K →
        (∀ y : Y, L (y,0) = 0) → ∃ u : X → ℝ, LiftRead p inc O A L u := by
  classical
  obtain ⟨inc,hi,hr,hj,_,hBuild⟩ :=
    OriginalNormalLiftExtendsByZeroOnTheSamePhysicalCollar.the_same_flat_lift_has_a_smooth_physical_zero_extension_and_the_actual_outward_trace
  refine ⟨inc,hi,hr,hj,?_⟩
  intro O
  obtain ⟨_,_,A,hA,hLift⟩ := hBuild O r₁ τ p (by norm_num [r₁]) (by norm_num [r₁])
    (by norm_num [τ]) (by norm_num [τ]) hp
  refine ⟨A,hA,?_⟩
  intro L hL hSupp h0
  let u : X → ℝ := fun x => if x ∈ V O then L (read (J O x)) else 0
  obtain ⟨hu,hc,hs,_,hT,_,he⟩ := hLift L hL hSupp h0
  exact ⟨u,hu,hc,hs,hT,he⟩

run_cmd recordBoundary "ACTUAL_LOCALIZATIONS_AND_BOTH_ACTUAL_FLAT_AND_PHYSICAL_LIFTS_BOUND"

private theorem bound_component {p A B M : ℝ} (hp : 2 < p) (hA : 0 < A) (hB : 0 < B)
    (hM : 0 < M) {g : X → ℝ} {h : Y → ℝ} {L : W → ℝ} {u : X → ℝ}
    (hSf : surfNorm p g < ⊤)
    (h₀ : flatNorm p h ≤ ENNReal.ofReal A * surfNorm p g)
    (h₁ : slab p L ≤ ENNReal.ofReal B * flatNorm p h)
    (h₂ : W₂ p u ≤ M * (slab p L).toReal ^ (1/p)) :
    W₂ p u ≤ (M * (B*A) ^ (1/p)) * (surfNorm p g).toReal ^ (1/p) := by
  have hP : 0 ≤ B*A := (mul_pos hB hA).le
  have hle : slab p L ≤ ENNReal.ofReal (B*A) * surfNorm p g := by
    rw [ENNReal.ofReal_mul hB.le,mul_assoc]
    exact h₁.trans (mul_le_mul' le_rfl h₀)
  have hg : ENNReal.ofReal (B*A) * surfNorm p g ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf.ne
  have hR := Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hg hle)
    (one_div_nonneg.mpr (by linarith : 0 ≤ p))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hP,Real.mul_rpow hP ENNReal.toReal_nonneg] at hR
  exact (h₂.trans (mul_le_mul_of_nonneg_left hR hM.le)).trans_eq (mul_assoc _ _ _).symm

private structure LocalPiece (p A : ℝ) (j : I) (g u : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  support : tsupport u ⊆ annulus
  boundary : ∀ x : ↥S, u x = 0 ∧ fderiv ℝ u x x = partition j x * g x
  bound : W₂ p u ≤ A * (surfNorm p g).toReal ^ (1/p)

private theorem component (p : ℝ) (hp : 2 < p) (inc : Inc)
    (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (hr : ∀ w, read (join inc w) = w) (hj : ∀ z, join inc (read z) = z)
    (j : I) (O : OMap) (χ : Y → ℝ) (k : NNReal)
    (hPole : O (b n) = pole j)
    (hPart : tsupport (partition j) ⊆ {x : X | 1/4 ≤ inner ℝ x (pole j)})
    (hRead : ∀ y : ↥D₃, χ y = partition j (θ O (inc y)))
    (hχ : ContDiff ℝ ∞ χ) (hLip : LipschitzWith k χ) (hRange : ∀ y, χ y ∈ Icc (0:ℝ) 1)
    (hSupp : tsupport χ ⊆ closedBall 0 r₀)
    (hP : ∃ A > (0:ℝ), ∀ L : W → ℝ, ContDiff ℝ ∞ L → tsupport L ⊆ K →
        (∀ y : Y, L (y,0) = 0) → ∃ u : X → ℝ, LiftRead p inc O A L u) :
    ∃ A > (0:ℝ), ∀ g : X → ℝ, ContDiff ℝ ∞ g → surfNorm p g < ⊤ →
      ∃ u : X → ℝ, LocalPiece p A j g u := by
  obtain ⟨A,hA,hLoc⟩ := localize_same p hp inc hi hr O χ k hχ hLip hRange hSupp
  obtain ⟨B₀,hB,hFlat⟩ := flat_supplier p hp
  obtain ⟨M,hM,hPhys⟩ := hP
  let K₀ := M * (B₀*A) ^ (1/p)
  have hK : 0 < K₀ := mul_pos hM (Real.rpow_pos_of_pos (mul_pos hB hA) _)
  refine ⟨K₀,hK,?_⟩
  intro g hg hSurf
  obtain ⟨h,hh,hhs,hLocal,hVal⟩ := hLoc g hg
  obtain ⟨L,hL,hLs,hT,hFlatBound⟩ := hFlat h hh hhs
  obtain ⟨u,hu⟩ := hPhys L hL hLs (fun y => (hT y).1)
  refine ⟨u,hu.smooth,hu.compact,hu.support.trans (foot_in_annulus hr O),?_,
    bound_component hp hA hB hM hSurf hLocal hFlatBound hu.bound⟩
  intro x
  obtain ⟨hzero,hIn,hOut⟩ := hu.boundary (x : X) x.property
  refine ⟨hzero,?_⟩
  have hxC : (x : X) ∈ C := sphere_subset_closedBall x.property
  have hWithin := within_value hu.smooth hxC
  rw [← hWithin]
  by_cases hv : (x : X) ∈ V O
  · obtain ⟨hy,ht,hθ⟩ := actual_normal_chart hr hj O x.property hv
    let y : ↥D₃ := ⟨(read (J O x)).1,hy⟩
    have hPair : read (J O x) = ((y : Y),0) := Prod.ext rfl ht
    calc
      _ = -(dTime L ((y : Y),0)) := (hIn hv).trans (congrArg (fun w => -(dTime L w)) hPair)
      _ = h y := (hT y).2
      _ = partition j (x : X) * g (x : X) := by
        rw [hVal y,hRead y]
        exact congrArg (fun z : X => partition j z * g z) hθ
  · have hχ0 : partition j (x : X) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hb := hPart hm
      apply hv
      change 0 < inner ℝ (x : X) (O (b n))
      rw [hPole]
      exact (by norm_num : (0:ℝ) < 1/4).trans_le hb
    rw [hOut hv,hχ0,zero_mul]

run_cmd recordBoundary "SAME_COMPONENTS_HAVE_PHYSICAL_SUPPORT_AND_THE_PARTITION_WEIGHTED_OUTWARD_TRACE"


set_option linter.unusedTactic false in
theorem the_same_unit_ball_has_a_global_normal_lift_controlled_by_its_actual_sphere_Besov_data :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let C := Metric.closedBall (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let b := S4StereographicMetric.basis;
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  ∀ p : ℝ, 2 < p →
    let surf := fun g : E4 → ℝ =>
      (∫⁻ x : S, ENNReal.ofReal (|g (x : E4)| ^ p) ∂σ) +
      ∫⁻ q : S × S, ENNReal.ofReal (|g (q.2 : E4) - g (q.1 : E4)| ^ p /
        (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
    let N := fun f : E4 → ℝ => (eLpNorm f (ENNReal.ofReal p) μ).toReal;
    let W₂ := fun u : E4 → ℝ => N u + (∑ i : Fin 4, N (dc u i)) +
      ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc u i) j);
    ∃ A > (0 : ℝ), ∀ g : E4 → ℝ, ContDiff ℝ ∞ g → surf g < ⊤ →
      ∃ L : E4 → ℝ, ContDiff ℝ ∞ L ∧ HasCompactSupport L ∧
        (∀ x ∈ tsupport L, (3/4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5/4) ∧
        (∀ x : S, L (x : E4) = 0 ∧ fderiv ℝ L (x : E4) (x : E4) = g (x : E4) ∧
          fderivWithin ℝ L C (x : E4) (x : E4) = g (x : E4)) ∧
        W₂ L ≤ A * (surf g).toReal ^ (1 / p) := by
  classical
  intro E4 ball closed sphere mu measureSphere basis dist normalRead p hp surf N₀ Wnorm
  obtain ⟨_,_,_,_,hPartition,_,hOne,inc',hi',O,χ,k,hPole,hχ⟩ :=
    OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars.the_same_original_sphere_has_eight_actual_smooth_cutoffs_with_the_literal_chart_read
  obtain ⟨inc,hi,hr,hj,hPhys⟩ := physical_supplier p hp
  have hInc : inc' = inc := sameInc hi' hi
  subst inc'
  have hComponent (j : I) : ∃ A > (0:ℝ), ∀ g : X → ℝ,
      ContDiff ℝ ∞ g → surfNorm p g < ⊤ → ∃ u : X → ℝ, LocalPiece p A j g u := by
    obtain ⟨hRead,_,hχS,hLip,hRange,hSupp⟩ := hχ j
    exact component p hp inc hi hr hj j (O j) (χ j) (k j) (hPole j) (hPartition j).2.2
      hRead hχS hLip hRange hSupp (hPhys (O j))
  choose A hA hLift using hComponent
  have hSumPos : 0 < ∑ j : I, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  refine ⟨∑ j : I, A j,hSumPos,?_⟩
  intro g hg hSurf
  have hass (j : I) : ∃ u, LocalPiece p (A j) j g u := hLift j g hg hSurf
  choose u hu using hass
  let L : X → ℝ := fun x => ∑ j, u j x
  have hSm : ContDiff ℝ ∞ L := sum_smooth (fun j => (hu j).smooth)
  have hSupp := sum_annulus (fun j => (hu j).support)
  refine ⟨L,hSm,annulus_compact.of_isClosed_subset (isClosed_tsupport _) hSupp,hSupp,?_,?_⟩
  · intro x
    have h₀ : L (x : X) = 0 := by simp only [L, (hu _).boundary x |>.1, Finset.sum_const_zero]
    have hD : fderiv ℝ L (x : X) (x : X) = g (x : X) := by
      change fderiv ℝ (fun y => ∑ j, u j y) (x : X) (x : X) = _
      rw [pd_sum (fun j => (hu j).smooth)]
      calc
        _ = ∑ j : I, partition j (x : X) * g (x : X) :=
          Finset.sum_congr rfl (fun j _ => ((hu j).boundary x).2)
        _ = (∑ j : I, partition j (x : X)) * g (x : X) := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [hOne (x : X) x.property,one_mul]
    refine ⟨h₀,hD,?_⟩
    have hc : (x : X) ∈ C := sphere_subset_closedBall x.property
    have he := congrArg (fun M : X →L[ℝ] ℝ => M (x : X)) (within_value hSm hc)
    exact he.trans hD
  · change W₂ p L ≤ (∑ j : I, A j) * (surfNorm p g).toReal ^ (1/p)
    calc
      _ ≤ ∑ j : I, W₂ p (u j) := W₂_sum p hp (fun j => (hu j).smooth) (fun j => (hu j).compact)
      _ ≤ ∑ j : I, A j * (surfNorm p g).toReal ^ (1/p) :=
        Finset.sum_le_sum (fun j _ => (hu j).bound)
      _ = _ := (Finset.sum_mul _ _ _).symm


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsAssembledPhysicalBesovNormalLift
