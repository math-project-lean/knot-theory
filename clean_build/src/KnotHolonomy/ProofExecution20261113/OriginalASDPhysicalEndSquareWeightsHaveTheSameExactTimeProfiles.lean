import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1198:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4a1e51c34e1d_B1198_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (E e z) = χ z.2.val ∧ endWeight (!e) (E e z) = 0 ∧
      bodyWeight (E e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (E false) ∪ Set.range (E true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    ∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev sourceEnd := UnitS3 × Completion.PositiveTime

private theorem original_positive_ends_are_disjoint {K : Representative} (disk : ImmersedDisk K) :
    Disjoint (Set.range (ASDGeometry.openEndMap (d := disk) false))
      (Set.range (ASDGeometry.openEndMap (d := disk) true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at h
  have ht : (0 : ℝ) < b.2.val := b.2.property
  have he := positive_attachment_representative_is_unique (Completion.AmbientBoundary disk)
    (Quotient.exact h) ht
  have hb : Completion.outerBoundary disk b.1 = Completion.innerBoundary disk a.1 :=
    congrArg Prod.fst (Sum.inr.inj he)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint disk))
    ⟨(b.1,globalCollarTimeZero disk),rfl⟩
    ⟨(a.1,globalCollarTimeZero disk),(congrArg Subtype.val hb).symm⟩

set_option linter.style.haveILetI false in
private theorem completed_height_smooth_on_original_end {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ e : Bool, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (actualCompletedHeight d)
      (Set.range (ASDGeometry.openEndMap (d := d) e)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e
  let f : sourceEnd → Completion.Ambient d := ASDGeometry.openEndMap (d := d) e
  have hf : IsOpenEmbedding f := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hi : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases e
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  intro x hx
  have hx' : x ∈ Set.range f := hx
  letI : Nonempty sourceEnd := ⟨Classical.choose hx'⟩
  let chartInv := hf.toOpenPartialHomeomorph f
  let inv := chartInv.symm
  have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun z : sourceEnd => z.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hor : IsOpen (Set.range f) := hf.isOpen_range
  have htarget : chartInv.target = Set.range f := hf.toOpenPartialHomeomorph_target f
  have hcont : ContinuousAt inv x := by
    apply chartInv.continuousOn_symm.continuousAt
    rw [htarget]
    exact hor.mem_nhds hx'
  have hRight {y : Completion.Ambient d} (hy : y ∈ Set.range f) : f (inv y) = y :=
    hf.toOpenPartialHomeomorph_right_inv f hy
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ Set.range f := hor.mem_nhds hx'
  have hcomp : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (f ∘ inv) x := by
    have he : f ∘ inv =ᶠ[𝓝 x] id := hNear.mono (fun _ hy => hRight hy)
    exact contMDiffAt_id.congr_of_eventuallyEq he
  have hInv : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ inv x :=
    (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      ((hi.isImmersionAt (inv x)).isImmersionAtOfComplement_complement)).mpr ⟨hcont,hcomp⟩
  have hr : (actualCompletedHeight d) =ᶠ[𝓝 x] (fun y => (inv y).2.val) := by
    refine hNear.mono (fun y hy => ?_)
    have hh := actualCompletedHeight_openEnd d e (inv y)
    change actualCompletedHeight d (f (inv y)) = (inv y).2.val at hh
    rwa [hRight hy] at hh
  exact ((htime (inv x)).comp x hInv |>.congr_of_eventuallyEq hr).contMDiffWithinAt

run_cmd recordBoundary "SAME_OPEN_END_CHART_HAS_ITS_ACTUAL_SMOOTH_OUTWARD_TIME"

private def extendEnd {M : Type*} (R : Set M) (h : M → ℝ)
    (v : ℝ → ℝ) (off : ℝ) (x : M) : ℝ :=
  @ite ℝ (x ∈ R) (Classical.propDecidable _) (v (h x)) off

private theorem extendEnd_mem {M : Type*} {R : Set M} {h : M → ℝ}
    {v : ℝ → ℝ} {off : ℝ} {x : M} (hx : x ∈ R) :
    extendEnd R h v off x = v (h x) := by
  rw [extendEnd,ite_eq_left hx]

private theorem extendEnd_notMem {M : Type*} {R : Set M} {h : M → ℝ}
    {v : ℝ → ℝ} {off : ℝ} {x : M} (hx : x ∉ R) :
    extendEnd R h v off x = off := by
  rw [extendEnd,ite_eq_right hx]

private theorem extendEnd_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {R Far : Set M} (hR : IsOpen R) (hFar : IsClosed Far) (hSub : Far ⊆ R)
    {height : M → ℝ} (hHeight : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ height R)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (off : ℝ)
    (hDef : ∀ x ∈ R, x ∉ Far → v (height x) = off) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (extendEnd R height v off) := by
  intro x
  by_cases hx : x ∈ R
  · have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (v ∘ height) x :=
      ((contMDiff_iff_contDiff.mpr hv) (height x)).comp x
        ((hHeight x hx).contMDiffAt (hR.mem_nhds hx))
    apply hg.congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ R := hR.mem_nhds hx
    exact hNear.mono (fun _ hy => extendEnd_mem hy)
  · have hxFar : x ∈ Farᶜ := fun h => hx (hSub h)
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Farᶜ := hFar.isOpen_compl.mem_nhds hxFar
    have he : extendEnd R height v off =ᶠ[𝓝 x] fun _ => off := by
      refine hNear.mono (fun y hy => ?_)
      by_cases h : y ∈ R
      · exact (extendEnd_mem h).trans (hDef y h hy)
      · exact extendEnd_notMem h
    exact contMDiffAt_const.congr_of_eventuallyEq he

private theorem extendEnd_bounds {M : Type*} {R : Set M} {h : M → ℝ}
    {v : ℝ → ℝ} (hv : ∀ t, 0 ≤ v t ∧ v t ≤ 1) {off : ℝ}
    (ho : 0 ≤ off ∧ off ≤ 1) (x : M) :
    0 ≤ extendEnd R h v off x ∧ extendEnd R h v off x ≤ 1 := by
  by_cases hx : x ∈ R
  · rw [extendEnd_mem hx]
    exact hv _
  · rw [extendEnd_notMem hx]
    exact ho


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_actual_ambient_square_partition_has_exact_separated_end_time_profiles : literalOriginalJudgment.{u} := by

  intro K disk ν omega S
  let G := S.completion
  let M := Completion.Ambient disk
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  let angle : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition (t - 2)
  let chi : ℝ → ℝ := fun t => Real.sin (angle t)
  let zeta : ℝ → ℝ := fun t => Real.cos (angle t)
  have hShift : ContDiff ℝ ∞ (fun t : ℝ => t - 2) := contDiff_id.sub contDiff_const
  have hTrans : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t - 2)) :=
    Real.smoothTransition.contDiff.comp hShift
  have ha : ContDiff ℝ ∞ angle := contDiff_const.mul hTrans
  have hc : ContDiff ℝ ∞ chi := Real.contDiff_sin.comp ha
  have hz : ContDiff ℝ ∞ zeta := Real.contDiff_cos.comp ha
  have hAngle (t : ℝ) : 0 ≤ angle t ∧ angle t ≤ Real.pi / 2 := by
    have hp : 0 ≤ Real.pi / 2 := by positivity
    refine ⟨mul_nonneg hp (Real.smoothTransition.nonneg _),?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hp).trans_eq (mul_one _)
  have hChi (t : ℝ) : 0 ≤ chi t ∧ chi t ≤ 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (hAngle t).1
      ((hAngle t).2.trans (by linarith [Real.pi_pos])),Real.sin_le_one _⟩
  have hZeta (t : ℝ) : 0 ≤ zeta t ∧ zeta t ≤ 1 :=
    ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos,(hAngle t).1]) (hAngle t).2,Real.cos_le_one _⟩
  have hStart (t : ℝ) (ht : t ≤ 2) : chi t = 0 ∧ zeta t = 1 := by
    simp [chi,zeta,angle,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  have hFar (t : ℝ) (ht : 3 ≤ t) : chi t = 1 ∧ zeta t = 0 := by
    have ha' : 1 ≤ t - 2 := by linarith
    simp [chi,zeta,angle,Real.smoothTransition.one_of_one_le ha']
  have hChiSupp : tsupport chi ⊆ Set.Ioi (1 : ℝ) :=
    (show tsupport chi ⊆ Set.Ici (2 : ℝ) from closure_minimal (fun t ht => by
      change 2 ≤ t
      by_contra h
      exact ht (hStart t (le_of_lt (lt_of_not_ge h))).1) isClosed_Ici).trans
      (fun t ht => show (1 : ℝ) < t from lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht)
  have hDer : tsupport (deriv chi) ⊆ Set.Icc (2 : ℝ) 3 := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    apply ht
    by_cases hleft : t < 2
    · have hNear : ∀ᶠ y : ℝ in 𝓝 t, y < 2 := Iio_mem_nhds hleft
      have he : chi =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        hNear.mono (fun y hy => (hStart y (le_of_lt hy)).1)
      simpa only [deriv_const] using he.deriv_eq
    · have hright : 3 < t := lt_of_not_ge (fun h => hn ⟨le_of_not_gt hleft,h⟩)
      have hNear : ∀ᶠ y : ℝ in 𝓝 t, 3 < y := Ioi_mem_nhds hright
      have he : chi =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        hNear.mono (fun y hy => (hFar y (le_of_lt hy)).1)
      simpa only [deriv_const] using he.deriv_eq
  have hDerCompact : HasCompactSupport (deriv chi) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hDer
  refine ⟨hc,hz,hChi,hZeta,hStart,hFar,hChiSupp,hDer,hDerCompact,?_⟩
  run_tac liftM (recordBoundary "SAME_SIN_COS_PROFILES_AND_CLOSED_DERIVATIVE_SHELL")
  let E : Bool → sourceEnd → M := fun e => ASDGeometry.openEndMap (d := disk) e
  let region : Bool → Set M := fun e => Set.range (E e)
  let height : M → ℝ := actualCompletedHeight disk
  let far : Bool → Set M := fun e => actualFarAmbient disk e 2
  have hDisj : Disjoint (region false) (region true) := original_positive_ends_are_disjoint disk
  have hOp (e : Bool) : IsOpen (region e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.isOpen_range
    · exact G.outerOpenEnd_openEmbedding.isOpen_range
  have hCl (e : Bool) : IsClosed (far e) := actualFarAmbient_isClosed disk e 2 (by norm_num)
  have hReg (e : Bool) (y : M) :
      y ∈ far e ↔ ∃ p : sourceEnd, 2 ≤ p.2.val ∧ E e p = y :=
    actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) y
  have hFarSub (e : Bool) : far e ⊆ region e := by
    intro y hy
    obtain ⟨p,_,hp⟩ := (hReg e y).mp hy
    exact ⟨p,hp⟩
  have hHeight (e : Bool) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ height (region e) :=
    completed_height_smooth_on_original_end G e
  have heightEnd (e : Bool) (p : sourceEnd) : height (E e p) = p.2.val :=
    actualCompletedHeight_openEnd disk e p
  have hSmall (e : Bool) (x : M) (hx : x ∈ region e) (hxf : x ∉ far e) : height x ≤ 2 := by
    obtain ⟨p,rfl⟩ := hx
    rw [heightEnd]
    exact le_of_lt (lt_of_not_ge (fun h => hxf ((hReg e _).mpr ⟨p,h,rfl⟩)))
  let w (e : Bool) : M → ℝ := extendEnd (region e) height chi 0
  let a (e : Bool) : M → ℝ := extendEnd (region e) height zeta 1
  let body : M → ℝ := fun x => a false x * a true x
  have hw (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (w e) :=
    extendEnd_smooth (hOp e) (hCl e) (hFarSub e) (hHeight e) hc 0
      (fun x hx hn => (hStart (height x) (hSmall e x hx hn)).1)
  have ha' (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (a e) :=
    extendEnd_smooth (hOp e) (hCl e) (hFarSub e) (hHeight e) hz 1
      (fun x hx hn => (hStart (height x) (hSmall e x hx hn)).2)
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ body := (ha' false).mul (ha' true)
  have hwBound (e : Bool) (x : M) : 0 ≤ w e x ∧ w e x ≤ 1 :=
    extendEnd_bounds hChi (by norm_num) x
  have haBound (e : Bool) (x : M) : 0 ≤ a e x ∧ a e x ≤ 1 :=
    extendEnd_bounds hZeta (by norm_num) x
  have hbBound (x : M) : 0 ≤ body x ∧ body x ≤ 1 := by
    have h0 := haBound false x
    have h1 := haBound true x
    exact ⟨mul_nonneg h0.1 h1.1,(mul_le_of_le_one_left h1.1 h0.2).trans h1.2⟩
  have hOwnW (e : Bool) (p : sourceEnd) : w e (E e p) = chi p.2.val :=
    (extendEnd_mem (mem_range_self p)).trans (congrArg chi (heightEnd e p))
  have hOwnA (e : Bool) (p : sourceEnd) : a e (E e p) = zeta p.2.val :=
    (extendEnd_mem (mem_range_self p)).trans (congrArg zeta (heightEnd e p))
  have hOther (e : Bool) (p : sourceEnd) : E e p ∉ region (!e) := by
    cases e
    · exact fun hp => Set.disjoint_left.mp hDisj (mem_range_self p) hp
    · exact fun hp => Set.disjoint_left.mp hDisj hp (mem_range_self p)
  have hEnd (e : Bool) (p : sourceEnd) :
      w e (E e p) = chi p.2.val ∧ w (!e) (E e p) = 0 ∧ body (E e p) = zeta p.2.val := by
    refine ⟨hOwnW e p,extendEnd_notMem (hOther e p),?_⟩
    have hOpp : a (!e) (E e p) = 1 := extendEnd_notMem (hOther e p)
    cases e
    · change a false (E false p) * a true (E false p) = _
      change a true (E false p) = 1 at hOpp
      rw [hOwnA false p,hOpp,mul_one]
    · change a false (E true p) * a true (E true p) = _
      change a false (E true p) = 1 at hOpp
      rw [hOpp,hOwnA true p,one_mul]
  have hOut (x : M) (hx : x ∉ region false ∪ region true) :
      body x = 1 ∧ ∀ e, w e x = 0 := by
    have h0 : x ∉ region false := fun h => hx (Or.inl h)
    have h1 : x ∉ region true := fun h => hx (Or.inr h)
    have he0 : a false x = 1 := extendEnd_notMem h0
    have he1 : a true x = 1 := extendEnd_notMem h1
    refine ⟨?_,?_⟩
    · change a false x * a true x = 1
      rw [he0,he1,one_mul]
    · intro e
      cases e
      · exact extendEnd_notMem h0
      · exact extendEnd_notMem h1
  have hNorm (x : M) : body x ^ 2 + (w false x)^2 + (w true x)^2 = 1 := by
    by_cases h0 : x ∈ region false
    · obtain ⟨p,rfl⟩ := h0
      obtain ⟨h0,h1,hb0⟩ := hEnd false p
      change w true (E false p) = 0 at h1
      rw [hb0,h0,h1]
      simp [chi,zeta,add_comm]
    · by_cases h1 : x ∈ region true
      · obtain ⟨p,rfl⟩ := h1
        obtain ⟨h1,h0,hb1⟩ := hEnd true p
        change w false (E true p) = 0 at h0
        rw [hb1,h0,h1]
        simp [chi,zeta,add_comm]
      · obtain ⟨hh,he⟩ := hOut x (fun h => h.elim h0 h1)
        rw [hh,he false,he true]
        norm_num
  run_tac liftM (recordBoundary "ACTUAL_END_ZERO_ONE_EXTENSIONS_AND_NATIVE_SQUARE_SUM")
  have hBodySupp : tsupport body ⊆ {x : M | height x ≤ 3} := by
    apply closure_minimal _ (isClosed_le (actualCompletedHeight_continuous disk) continuous_const)
    intro x hx
    by_contra hn
    have hGt : 3 < height x := lt_of_not_ge hn
    obtain ⟨e,p,ht,he⟩ := actual_completed_height_above_core_is_on_an_original_end
      disk 3 (by norm_num) x hGt
    apply hx
    rw [← he,(hEnd e p).2.2]
    exact (hFar p.2.val ht.le).2
  have hBodyCompact : HasCompactSupport body :=
    (actualCompletedHeight_sublevel_isCompact disk 3 (by norm_num)).of_isClosed_subset
      (isClosed_tsupport _) hBodySupp
  have hEndSupp (e : Bool) : tsupport (w e) ⊆ far e := by
    apply closure_minimal _ (hCl e)
    intro x hx
    by_contra hn
    apply hx
    by_cases h : x ∈ region e
    · exact (extendEnd_mem h).trans (hStart (height x) (hSmall e x h hn)).1
    · exact extendEnd_notMem h
  exact ⟨w,body,hw,hb,hBodyCompact,hwBound,hbBound,hEnd,hOut,hNorm,hBodySupp,hEndSupp⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_actual_ambient_square_partition_has_exact_separated_end_time_profiles

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
