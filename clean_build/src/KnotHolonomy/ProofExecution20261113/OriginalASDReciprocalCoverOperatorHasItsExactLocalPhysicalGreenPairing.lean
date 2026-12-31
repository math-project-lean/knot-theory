import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1286:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ff7e1c485240_B1286_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open scoped ENNReal Pointwise

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1
private abbrev Deck := (X4 ≃ₗᵢ[ℝ] X4) × (Ad ≃ₗᵢ[ℝ] Ad)

private abbrev action {Gamma : Subgroup Deck} (g : Gamma) (f : X4 → Ad) : X4 → Ad :=
  fun x => g.val.2 (f (g.val.1.symm x))

private abbrev deckUnion {Gamma : Subgroup Deck} (O : Set X4) : Set X4 :=
  ⋃ g : Gamma, (g.val.1 : X4 → X4) '' O

private theorem free_orbit_has_separated_closed_neighborhood
    (Gamma : Subgroup Deck) [Fintype Gamma] {S : Set X4} (hS : IsOpen S)
    (x : X4) (hx : x ∈ S) (hFree : ∀ g : Gamma, g.val.1 x = x → g = 1) :
    ∃ O : Set X4, IsOpen O ∧ x ∈ O ∧ IsCompact (closure O) ∧ closure O ⊆ S ∧
      ∀ h k : Gamma, h ≠ k → Disjoint ((h.val.1 : X4 → X4) '' closure O)
        ((k.val.1 : X4 → X4) '' closure O) := by
  classical
  let others : Set X4 := (fun g : Gamma => g.val.1 x) '' {g : Gamma | g ≠ 1}
  have hFinite : others.Finite := (Set.toFinite {g : Gamma | g ≠ 1}).image _
  have hxNot : x ∉ others := by
    rintro ⟨g,hg,hgx⟩
    exact hg (hFree g hgx)
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (hS.sdiff hFinite.isClosed) x ⟨hx,hxNot⟩
  let O := Metric.ball x (r / 3)
  have hC : closure O ⊆ Metric.closedBall x (r / 3) := Metric.closure_ball_subset_closedBall
  refine ⟨O,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hC,
    ?_,?_⟩
  · intro y hy
    exact (hBall ((Metric.closedBall_subset_ball (by linarith : r / 3 < r)) (hC hy))).1
  · intro h k hne
    apply Disjoint.mono (Set.image_mono hC) (Set.image_mono hC)
    change Disjoint (h.val.1.toIsometryEquiv '' Metric.closedBall x (r / 3))
      (k.val.1.toIsometryEquiv '' Metric.closedBall x (r / 3))
    rw [h.val.1.toIsometryEquiv.image_closedBall, k.val.1.toIsometryEquiv.image_closedBall]
    have hGroup : k⁻¹ * h ≠ (1 : Gamma) := by
      intro hEq
      exact hne (inv_mul_eq_one.mp hEq).symm
    have hOther : (k⁻¹ * h).val.1 x ∈ others := ⟨k⁻¹ * h,hGroup,rfl⟩
    have hBound : r ≤ dist ((k⁻¹ * h).val.1 x) x := by
      exact le_of_not_gt fun hr' => (hBall hr').2 hOther
    have hDist : dist ((k⁻¹ * h).val.1 x) x = dist (h.val.1 x) (k.val.1 x) := by
      change dist (k.val.1.symm (h.val.1 x)) x = _
      calc
        _ = dist (k.val.1.symm (h.val.1 x)) (k.val.1.symm (k.val.1 x)) :=
          congrArg (dist (k.val.1.symm (h.val.1 x))) (k.val.1.symm_apply_apply x).symm
        _ = _ := k.val.1.symm.isometry.dist_eq _ _
    apply Metric.closedBall_disjoint_closedBall
    change r / 3 + r / 3 < dist (h.val.1 x) (k.val.1 x)
    rw [hDist] at hBound
    linarith

private theorem deckUnion_maps {Gamma : Subgroup Deck} (g : Gamma) (O : Set X4) :
    MapsTo (g.val.1 : X4 → X4) (deckUnion (Gamma := Gamma) O) (deckUnion (Gamma := Gamma) O) := by
  intro x hx
  obtain ⟨h,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨g*h,y,hy,rfl⟩

private abbrev sumDeck {Gamma : Subgroup Deck} [Fintype Gamma] (f : X4 → Ad) : X4 → Ad :=
  fun x => ∑ h : Gamma, action h f x

private theorem sumDeck_equivariant {Gamma : Subgroup Deck} [Fintype Gamma]
    (f : X4 → Ad) (g : Gamma) (x : X4) :
    sumDeck (Gamma := Gamma) f (g.val.1 x) = g.val.2 (sumDeck (Gamma := Gamma) f x) := by
  have he (y : X4) : g.val.2 (∑ h : Gamma, action h f (g.val.1.symm y)) =
      ∑ h : Gamma, action h f y := by
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    rfl
  have hh := he (g.val.1 x)
  rw [g.val.1.symm_apply_apply] at hh
  exact hh.symm

private theorem zero_outside_tsupport {F : Type*} [Zero F] {s : Set X4} (hs : IsClosed s)
    {f : X4 → F} (hzero : ∀ x ∉ s, f x = 0) : tsupport f ⊆ s := by
  apply closure_minimal _ hs
  intro x hx
  by_contra h
  exact hx (hzero x h)

private theorem sumDeck_smooth {Gamma : Subgroup Deck} [Fintype Gamma] {f : X4 → Ad}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sumDeck (Gamma := Gamma) f) :=
  ContDiff.sum fun g _ => g.val.2.contDiff.comp (hf.comp g.val.1.symm.contDiff)

private theorem sumDeck_tsupport {Gamma : Subgroup Deck} [Fintype Gamma] {O : Set X4}
    (hC : IsCompact (closure O)) {f : X4 → Ad} (hf : tsupport f ⊆ O) :
    tsupport (sumDeck (Gamma := Gamma) f) ⊆ deckUnion (Gamma := Gamma) (closure O) := by
  have hc : IsCompact (deckUnion (Gamma := Gamma) (closure O)) :=
    isCompact_iUnion fun g => hC.image g.val.1.continuous
  apply zero_outside_tsupport hc.isClosed
  intro x hx
  apply Finset.sum_eq_zero
  intro g _
  have hg : g.val.1.symm x ∉ tsupport f := fun hs => hx
    (Set.mem_iUnion.mpr ⟨g,g.val.1.symm x,subset_closure (hf hs),g.val.1.apply_symm_apply x⟩)
  simp only [action, image_eq_zero_of_notMem_tsupport hg, map_zero]

private theorem sumDeck_on_one_neighborhood {Gamma : Subgroup Deck} [Fintype Gamma]
    {O : Set X4} (hSep : ∀ h k : Gamma, h ≠ k →
      Disjoint ((h.val.1 : X4 → X4) '' closure O) ((k.val.1 : X4 → X4) '' closure O))
    {f : X4 → Ad} (hf : tsupport f ⊆ O) :
    EqOn (sumDeck (Gamma := Gamma) f) f O := by
  classical
  intro x hx
  have hOther (g : Gamma) (hg : g ≠ 1) : action g f x = 0 := by
    have hSupp : g.val.1.symm x ∉ tsupport f := by
      intro hz
      have hG : x ∈ (g.val.1 : X4 → X4) '' closure O :=
        ⟨g.val.1.symm x,subset_closure (hf hz),g.val.1.apply_symm_apply x⟩
      have hOne : x ∈ ((1 : Gamma).val.1 : X4 → X4) '' closure O :=
        ⟨x,subset_closure hx,rfl⟩
      exact Set.disjoint_left.mp (hSep g 1 hg) hG hOne
    simp only [action, image_eq_zero_of_notMem_tsupport hSupp, map_zero]
  change (∑ g : Gamma, action g f x) = f x
  rw [Finset.sum_eq_single (1 : Gamma) (fun g _ hg => hOther g hg) (fun h => (h (Finset.mem_univ _)).elim)]
  rfl

run_cmd recordBoundary "FREE_FINITE_ORBIT_AND_LITERAL_UNNORMALIZED_TESTS_CHECKED"

private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem local_operator_germ (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) {f g : X4 → Ad} {x : X4} (hfg : f =ᶠ[𝓝 x] g) :
    localOperator gram lower zero f x = localOperator gram lower zero g x := by
  have h₂ (j : Fin 4) : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (axis j)) := hfg.fderiv.fun_comp (fun L => L (axis j))
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : X4 →L[ℝ] Ad => (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (axis i))
      (h₂ j).fderiv_eq
  unfold localOperator
  rw [hPrincipal, hfg.fderiv_eq, hfg.eq_of_nhds]

private abbrev packZero (f : X4 → Ad) (x : X4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X4) Ad :=
  ContinuousMultilinearMap.uncurry0 ℝ X4 (f x)

private theorem pack_smooth {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (packZero f) := by
  let uncurry := ContinuousMultilinearMap.uncurry0 ℝ X4 (G' := Ad)
  have hUncurry : IsBoundedLinearMap ℝ uncurry := by
    refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · intro a b
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro c a
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro a
      change ‖ContinuousMultilinearMap.uncurry0 ℝ X4 a‖ ≤ 1 * ‖a‖
      simp only [ContinuousMultilinearMap.uncurry0_norm, one_mul, le_refl]
  exact hUncurry.contDiff.comp hf

private theorem pack_support (f : X4 → Ad) : tsupport (packZero f) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  apply hx
  apply ContinuousMultilinearMap.ext
  intro v
  change f x = (0 : Ad)
  exact image_eq_zero_of_notMem_tsupport h


private theorem scalar_on_supported_test {U Q : Set X4} (hU : IsOpen U) (hQU : Q ⊆ U)
    (hQ : IsClosed Q) {w : X4 → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Q) :
    ContDiff ℝ ∞ (fun x => w x • f x) ∧ tsupport (fun x => w x • f x) ⊆ Q := by
  refine ⟨?_,zero_outside_tsupport hQ ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ((hw x hx).contDiffAt (hU.mem_nhds hx)).smul hf.contDiffAt
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hQU (hs h)))
      apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      change f y = 0 at hy
      rw [hy, smul_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), smul_zero]

private theorem scalar_preserves_orbit_equivariance {Gamma : Subgroup Deck}
    {Q : Set X4}
    {w : X4 → ℝ} (hw : ∀ (g : Gamma) x, x ∈ Q → w (g.val.1 x) = w x)
    {f : X4 → Ad} (hs : tsupport f ⊆ Q)
    (he : ∀ (g : Gamma) x, f (g.val.1 x) = g.val.2 (f x)) (g : Gamma) (x : X4) :
    w (g.val.1 x) • f (g.val.1 x) = g.val.2 (w x • f x) := by
  by_cases hx : x ∈ Q
  · rw [hw g x hx, he, map_smul]
  · have h0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp only [he, h0, map_zero, smul_zero]

private theorem sumDeck_zero_off_open_union {Gamma : Subgroup Deck} [Fintype Gamma]
    {O : Set X4} {f : X4 → Ad} (hf : tsupport f ⊆ O) {x : X4}
    (hx : x ∉ deckUnion (Gamma := Gamma) O) :
    sumDeck (Gamma := Gamma) f x = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  have hg : g.val.1.symm x ∉ tsupport f := fun hs => hx
    (Set.mem_iUnion.mpr ⟨g,g.val.1.symm x,hf hs,g.val.1.apply_symm_apply x⟩)
  simp only [action, image_eq_zero_of_notMem_tsupport hg, map_zero]

private theorem current_weighted_measure_integrable {W Q : Set X4}
    (hQ : IsCompact Q) (hWQ : W ⊆ Q)
    {ρ f : X4 → ℝ} (hρ : Continuous ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (hf : ContinuousOn f Q) :
    Integrable f ((volume.restrict W).withDensity (fun x => ENNReal.ofReal (ρ x))) := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) ((volume : Measure X4).restrict W) :=
    hρ.measurable.ennreal_ofReal.aemeasurable
  have hFin : ∀ᵐ x ∂((volume : Measure X4).restrict W), ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  apply (integrable_withDensity_iff_integrable_smul₀' hm hFin).2
  have hi : IntegrableOn (fun x => ρ x * f x) Q volume :=
    (hρ.continuousOn.mul hf).integrableOn_compact hQ
  have hiW : Integrable (fun x => ρ x * f x) ((volume : Measure X4).restrict W) :=
    hi.mono_set hWQ
  simpa only [ENNReal.toReal_ofReal (hρPos _), smul_eq_mul] using hiW

private theorem transfer_original_restricted_pairing
    {Y : Type*} [MeasurableSpace Y] {Z W : Set X4} {target : Set Y}
    {phi : Z → Y} {μ : Measure Y} {ν : Measure Z} {m : Measure X4}
    (hZ : MeasurableSet Z) (hPhi : MeasurePreserving phi ν (μ.restrict target))
    (hInc : MeasurePreserving (Subtype.val : Z → X4) (ν.restrict (Subtype.val ⁻¹' W)) m)
    {p : Y → ℝ} {g : X4 → ℝ}
    (hp : Integrable p μ) (hpZero : ∀ y ∉ target, p y = 0)
    (hgZero : ∀ x ∉ W, g x = 0) (he : ∀ z : Z, p (phi z) = g z.val) :
    (∫ y, p y ∂μ) = ∫ x, g x ∂m := by
  calc
    _ = ∫ y, p y ∂(μ.restrict target) := (setIntegral_eq_integral_of_forall_compl_eq_zero hpZero).symm
    _ = ∫ z, p (phi z) ∂ν := by
      rw [← hPhi.map_eq]
      exact integral_map hPhi.measurable.aemeasurable (by
        rw [hPhi.map_eq]
        exact hp.integrableOn.aestronglyMeasurable)
    _ = ∫ z : Z, g z.val ∂ν := integral_congr_ae (Eventually.of_forall he)
    _ = ∫ z : Z, g z.val ∂(ν.restrict (Subtype.val ⁻¹' W)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hgZero z.val hz).symm
    _ = _ := hInc.integral_comp (MeasurableEmbedding.subtype_coe hZ) _

private theorem finite_orbit_integral_folds
    {Gamma : Subgroup Deck} [Fintype Gamma] {O : Set X4} (hO : IsOpen O)
    (hSep : ∀ h k : Gamma, h ≠ k →
      Disjoint ((h.val.1 : X4 → X4) '' O) ((k.val.1 : X4 → X4) '' O))
    {m : Measure X4} (hRestrict : m.restrict (deckUnion (Gamma := Gamma) O) = m)
    (hMP : ∀ h : Gamma, MeasurePreserving (h.val.1 : X4 → X4) m m)
    {F f : X4 → ℝ} (hF : Integrable F m)
    (he : ∀ (h : Gamma) x, x ∈ O → F (h.val.1 x) = f x) :
    (∫ x, F x ∂m) = (Fintype.card Gamma : ℝ) * ∫ x, f x ∂(m.restrict O) := by
  have hM (g : Gamma) : MeasurableSet ((g.val.1 : X4 → X4) '' O) :=
    (g.val.1.toHomeomorph.isOpenMap O hO).measurableSet
  have hEach (g : Gamma) :
      (∫ x in (g.val.1 : X4 → X4) '' O, F x ∂m) = ∫ x in O, f x ∂m := by
    have hp : MeasurePreserving (g.val.1 : X4 → X4) (m.restrict O)
        (m.restrict ((g.val.1 : X4 → X4) '' O)) := by
      refine ⟨(hMP g).measurable,?_⟩
      have hPre : (g.val.1 : X4 → X4) ⁻¹' ((g.val.1 : X4 → X4) '' O) = O :=
        Set.preimage_image_eq _ g.val.1.injective
      have heq := Measure.restrict_map (μ := m) (hMP g).measurable (hM g)
      rw [hPre, (hMP g).map_eq] at heq
      exact heq.symm
    rw [← hp.integral_comp g.val.1.toHomeomorph.measurableEmbedding F]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet (μ := m)] with x hx
    exact he g x hx
  calc
    _ = ∫ x in deckUnion (Gamma := Gamma) O, F x ∂m := by rw [hRestrict]
    _ = ∑ g : Gamma, ∫ x in (g.val.1 : X4 → X4) '' O, F x ∂m :=
      integral_iUnion_fintype hM hSep (fun _ => hF.integrableOn)
    _ = _ := by simp only [hEach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

run_cmd recordBoundary "SAME_MEASURED_ORBIT_TRANSFER_AND_SUPPORTED_WEIGHT_HELPERS_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_reciprocal_reference_operator_is_the_physical_green_partner_off_axis :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d),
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
  let ad0 := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let V := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let End := ad →L[ℝ] ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
  let Nnative := fun (T : ASDAdjoint.CovariantTensor S.bundle 0) (p : P) =>
    ((S.weight p)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q) p 0;
  ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
    (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
    let IsActual := fun (h : Gamma) (j : ℤ) =>
      (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
      (∀ a : ad, h.val.2 a = C.isotropy j a);
    (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
    (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pcover := fun (theta : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ theta y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ theta x (d i))) + zero x (theta x);
      (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (theta : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ theta U →
        (∀ z : Z, theta z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : Z, Pcover theta z.val = C.fiberIsometry z (Nnative T (pc z))) →
      let act := fun (h : Gamma) (theta : V → ad) x => h.val.2 (theta (h.val.1.symm x));
      (∀ (f : V → ad), ContDiff ℝ ∞ f →
        ContDiffOn ℝ ∞ (Pcover f) U ∧ tsupport (Pcover f) ⊆ tsupport f ∧
        ∀ (h : Gamma) x, x ∈ U → Pcover (act h f) x = act h (Pcover f) x) ∧
      (∀ (weightLift : V → ℝ), ContDiffOn ℝ ∞ weightLift U →
        (∀ x ∈ U, 0 < weightLift x) →
        (∀ z : Z, weightLift z.val = S.weight (pc z)) →
        let Qstar := fun (v : V → ad) (x : V) =>
          (weightLift x)^2 • Pcover (fun y => ((weightLift y)⁻¹)^2 • v y) x;
        let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        ∀ (a : P), let ec := originalComplementAdaptedChart G C.chart a;
          ∀ z : Z, pc z ∈ ec.target →
          ∃ O : Set V, IsOpen O ∧ z.val ∈ O ∧ IsCompact (closure O) ∧ closure O ⊆ Z ∧
            (∀ y : Z, y.val ∈ closure O → pc y ∈ ec.target) ∧
            (∀ h k : Gamma, h ≠ k →
              Disjoint ((h.val.1 : V → V) '' closure O) ((k.val.1 : V → V) '' closure O)) ∧
            let phys := ((volume : Measure V).restrict O).withDensity (fun x => ENNReal.ofReal (rho x));
            let Test := fun (f : V → ad) => ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O;
            ∀ f v : V → ad, Test f → Test v →
              Integrable (fun x : V => inner ℝ (Pcover f x) (v x)) phys ∧
              Integrable (fun x : V => inner ℝ (f x) (Qstar v x)) phys ∧
              (∫ x : V, inner ℝ (Pcover f x) (v x) ∂phys) =
                ∫ x : V, inner ℝ (f x) (Qstar v x) ∂phys)
:= by
  classical
  intro K d ν omega S hGeom s
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc (z : Z) := ASDAdjoint.coverPoint ν C.chart z
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  let Nnative (T : ASDAdjoint.CovariantTensor S.bundle 0) (q : P) :=
    ((S.weight q)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun y => S.weight y • T y) q 0
  dsimp only
  intro hAdj hTan _hWeightNative hWeightPos Gamma _ hMaps hFromDeck hToDeck hFree
    gram lower zero hGram hGramPos hLower hZero hNative
  have hOperator :=
    OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck.the_actual_weighted_scalar_local_operator_is_deck_equivariant_at_every_point_of_the_cover
      S hGeom s Gamma hMaps hFromDeck hToDeck hFree gram lower zero hGram hGramPos hLower hZero hNative
  refine ⟨hOperator,?_⟩
  intro weightLift hWeightSmooth hLiftPos hWeightRead a z hz
  let L := localOperator gram lower zero
  let reciprocal (v : X4 → Ad) (x : X4) :=
    (weightLift x)^2 • L (fun y => ((weightLift y)⁻¹)^2 • v y) x
  let ec := originalComplementAdaptedChart G C.chart a
  let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  have hUOpen : IsOpen U := C.uniformizing_open
  have hZOpen : IsOpen Z := original_off_axis_source_isOpen G ν C.chart
  have hZU : Z ⊆ U := fun _ hy => hy.1
  let N := ASDGeometry.normalUniformizingCoordinates ν
  have hN (y : Z) : N y.val ∈ ec.source := by
    change y.val ∈ ASDGeometry.normalUniformizingCoordinates ν ⁻¹'
      (originalComplementAdaptedChart G C.chart a).source
    rw [original_adapted_chart_normal_cover_preimage]
    exact y.property
  have hPC : Continuous pc := by
    have hpoint (y : Z) : pc y = ec (N y.val) := by
      symm
      exact Subtype.ext (original_complement_adapted_chart_value G C.chart a (N y.val) (hN y))
    have hNCont : Continuous (fun y : Z => N y.val) :=
      (ASDGeometry.normalUniformizingCoordinates_continuous ν).comp continuous_subtype_val
    rw [show pc = ec ∘ (fun y : Z => N y.val) from funext hpoint, ← continuousOn_univ]
    exact ec.continuousOn.comp hNCont.continuousOn (fun y _ => hN y)
  let near : Set X4 := (Subtype.val : Z → X4) '' (pc ⁻¹' ec.target)
  have hNear : IsOpen near := hZOpen.isOpenMap_subtype_val _ (ec.open_target.preimage hPC)
  obtain ⟨O,hO,hzO,hC,hCNear,hDisjoint⟩ :=
    free_orbit_has_separated_closed_neighborhood Gamma hNear z.val ⟨z,hz,rfl⟩ (hFree z)
  have hCZ : closure O ⊆ Z := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := hCNear hy
    exact w.property
  have hCT (y : Z) (hy : y.val ∈ closure O) : pc y ∈ ec.target := by
    obtain ⟨w,hw,he⟩ := hCNear hy
    exact (Subtype.ext he : w = y) ▸ hw
  let W := deckUnion (Gamma := Gamma) O
  let Q := deckUnion (Gamma := Gamma) (closure O)
  have hQ : IsCompact Q := isCompact_iUnion fun g : Gamma => hC.image g.val.1.continuous
  have hOQ : O ⊆ Q := fun x hx => Set.mem_iUnion.mpr ⟨(1 : Gamma),x,subset_closure hx,rfl⟩
  have hOW : O ⊆ W := fun x hx => Set.mem_iUnion.mpr ⟨(1 : Gamma),x,hx,rfl⟩
  have hWQ : W ⊆ Q := by
    intro x hx
    obtain ⟨g,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨g,y,subset_closure hy,rfl⟩
  have hW : IsOpen W := isOpen_iUnion fun g : Gamma => g.val.1.toHomeomorph.isOpenMap _ hO
  have hWC : IsCompact (closure W) :=
    hQ.of_isClosed_subset isClosed_closure (closure_minimal hWQ hQ.isClosed)
  have hQMaps (g : Gamma) : MapsTo (g.val.1 : X4 → X4) Q Q := deckUnion_maps g (closure O)
  have hWMaps (g : Gamma) : MapsTo (g.val.1 : X4 → X4) W W := deckUnion_maps g O
  have hZMaps (g : Gamma) (y : Z) : g.val.1 y.val ∈ Z := by
    obtain ⟨k,hBase,_⟩ := hFromDeck g
    rw [hBase]
    exact actual_original_deck_preserves_off_axis_source S.bundle C k y.val y.property
  have hPointOrbit (g : Gamma) (y : Z) :
      pc ⟨g.val.1 y.val,hZMaps g y⟩ = pc y := by
    obtain ⟨k,hBase,_⟩ := hFromDeck g
    apply Subtype.ext
    change phi (g.val.1 y.val) = phi y.val
    rw [hBase]
    exact C.deck_base k y.val y.property.1
  have hQNear : Q ⊆ near := by
    intro x hx
    obtain ⟨g,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    let yZ : Z := ⟨y,hCZ hy⟩
    refine ⟨⟨g.val.1 y,hZMaps g yZ⟩,?_,rfl⟩
    change pc ⟨g.val.1 yZ.val,hZMaps g yZ⟩ ∈ ec.target
    rw [hPointOrbit]
    exact hCT yZ hy
  have hQZ : Q ⊆ Z := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hQNear hx
    exact y.property
  have hQU : Q ⊆ U := hQZ.trans hZU
  have hOZ : O ⊆ Z := hOQ.trans hQZ
  have hSep : ∀ g h : Gamma, g ≠ h → Disjoint ((g.val.1 : X4 → X4) '' O)
      ((h.val.1 : X4 → X4) '' O) :=
    fun g h hne => (hDisjoint g h hne).mono (Set.image_mono subset_closure) (Set.image_mono subset_closure)
  have hWeightInv (g : Gamma) (x : X4) (hx : x ∈ Q) :
      weightLift (g.val.1 x) = weightLift x := by
    let y : Z := ⟨x,hQZ hx⟩
    let gy : Z := ⟨g.val.1 x,hZMaps g y⟩
    calc
      _ = S.weight (pc gy) := hWeightRead gy
      _ = S.weight (pc y) := congrArg S.weight (hPointOrbit g y)
      _ = _ := (hWeightRead y).symm
  let A0 := phi '' Q
  let physSupport : Set P := (Subtype.val : P → Completion.Ambient d) ⁻¹' A0
  have hAC : IsCompact A0 := hQ.image_of_continuousOn fun x hx =>
    (actual_original_uniformizing_map_continuousAt G ν C.chart x (hQU hx)).continuousWithinAt
  have hClosed : IsClosed physSupport := hAC.isClosed.preimage continuous_subtype_val
  have hSupportTarget : physSupport ⊆ ec.target := by
    intro p hp
    obtain ⟨x,hx,hxp⟩ := hp
    obtain ⟨y,hy,hyx⟩ := hQNear hx
    have he : pc y = p := by
      apply Subtype.ext
      change phi y.val = p.val
      rw [hyx, hxp]
    exact he ▸ hy
  run_tac liftM (recordBoundary "ACTUAL_FREE_NEIGHBORHOOD_IN_THE_SAME_NATIVE_TARGET")

  let mZ := ((volume : Measure X4).comap (Subtype.val : Z → X4)).withDensity
    (fun y => ENNReal.ofReal (rho y.val))
  let mW := ((volume : Measure X4).restrict W).withDensity (fun y => ENNReal.ofReal (rho y))
  let mO := ((volume : Measure X4).restrict O).withDensity (fun y => ENNReal.ofReal (rho y))
  have hPhi : MeasurePreserving pc mZ (S.measure.restrict ec.target) := by
    have hi :=
      OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
        S hGeom s a
    have hChart : C.chart = S.metricData.normalCharts s := hi.1
    have hm (c : _) (hc : c = S.metricData.normalCharts s) :
        let Zc := ASDAdjoint.OffAxisSource (G := G) ν c;
        MeasurePreserving (ASDAdjoint.coverPoint ν c)
          (((volume : Measure X4).comap (Subtype.val : Zc → X4)).withDensity
            (fun y => ENNReal.ofReal (rho y.val)))
          (S.measure.restrict (originalComplementAdaptedChart G c a).target) := by
      subst c
      exact hi.2.1
    exact hm C.chart hChart
  obtain ⟨hRho,hPosRho,_hRhoDeck,hMeasures⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  obtain ⟨_hAxisFlat,_hAxisPhys,hTransport,_hBounds,hInclusion⟩ :=
    hMeasures Gamma (fun g => by obtain ⟨k,hk,_⟩ := hFromDeck g; exact ⟨k,hk⟩)
      W hW hWC hWMaps
  have hInc : MeasurePreserving (Subtype.val : Z → X4) (mZ.restrict (Subtype.val ⁻¹' W)) mW :=
    hInclusion Z hZOpen.measurableSet (fun _ hx => hQZ (hWQ hx.1))
  have hMRW : mW.restrict W = mW := by
    unfold mW
    rw [restrict_withDensity hW.measurableSet,
      Measure.restrict_restrict hW.measurableSet, Set.inter_self]
  have hMRO : mW.restrict O = mO := by
    unfold mW mO
    rw [restrict_withDensity hO.measurableSet,
      Measure.restrict_restrict hO.measurableSet, Set.inter_eq_left.mpr hOW]
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_VOLUME_AND_DECK_INVARIANT_RESTRICTIONS")
  let Core (k : ℕ) := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 0 k
  let delta := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
  let j0 (T : ASDAdjoint.CovariantTensor S.bundle 0) :=
    CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T 0
  let j1 (T : ASDAdjoint.CovariantTensor S.bundle 0) (p : P) :=
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 p)
  let compactPart (T : ASDAdjoint.CovariantTensor S.bundle 0) :=
    closure ((Subtype.val : P → Completion.Ambient d) '' {p : P | T p 0 ≠ 0})
  have hCompact (T : ASDAdjoint.CovariantTensor S.bundle 0)
      (ht : ∀ p : P, p ∉ physSupport → T p = 0) : IsCompact (compactPart T) := by
    apply hAC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hAC.isClosed
    rintro _ ⟨p,hp,rfl⟩
    by_contra hpa
    exact hp (by rw [ht p hpa]; rfl)
  let orderOne (c : Core 2) : Core 1 := by
    refine ⟨⟨c.val.val,c.val.property.1,?_⟩,c.property⟩
    intro j
    exact c.val.property.2 ⟨j.val,by have hj := j.isLt; omega⟩
  have hOrderRead (c : Core 2) : (orderOne c).val.val = c.val.val := rfl
  have hDeltaMem (a : Core 2) : MemLp (j0 (delta a.val.val)) 2 S.measure := by
    obtain ⟨b,hb⟩ := same_original_raw_scalar_delta_is_original_zero_order_core S hGeom 2 le_rfl a
    exact (congrArg (fun T => MemLp (j0 T) 2 S.measure) hb).mp (b.val.property.2 0)
  have hGradMem (a : Core 2) : MemLp (j1 a.val.val) 2 S.measure :=
    (originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension).toLinearIsometry.toContinuousLinearMap.comp_memLp'
      (a.val.property.2 1)
  obtain ⟨_,_,hCore⟩ :=
    OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core.the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound
      S hGeom hAdj hTan s Q hQ hQU
  have makeCore (f : X4 → Ad) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Q)
      (he : ∀ (g : Gamma) x, f (g.val.1 x) = g.val.2 (f x)) :
      ∃ a : Core 2, (∀ p : P, p ∉ physSupport → a.val.val p = 0) ∧
        ∀ y : Z, f y.val = C.fiberIsometry y (a.val.val (pc y) 0) := by
    have hPackS : tsupport (packZero f) ⊆ Q := (pack_support f).trans hs
    have hPackK : HasCompactSupport (packZero f) :=
      hQ.of_isClosed_subset (isClosed_tsupport _) hPackS
    have hPackD (k : ℤ) (x : X4) (v : Fin 0 → X4) :
        packZero f (ASDAdjoint.deckCoordinates ν k x)
            (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v j)) =
          C.isotropy k (packZero f x v) := by
      obtain ⟨g,hBase,hFiber⟩ := hToDeck k
      change f (ASDAdjoint.deckCoordinates ν k x) = C.isotropy k (f x)
      rw [← hBase x, he g x, hFiber]
    obtain ⟨t,ht,_⟩ := hCore (packZero f) (pack_smooth hf) hPackS hPackD
    obtain ⟨_,hsupp,_,_,hRead⟩ :=
      OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s (packZero f) (pack_smooth hf) hPackK (hPackS.trans hQU) hPackD
    refine ⟨t,?_,?_⟩
    · intro p hp
      rw [ht]
      exact hsupp p (fun h => hp (Set.image_mono hPackS h))
    · intro y
      rw [ht]
      have hr := hRead y (0 : Fin 0 → X4)
      change C.fiberIsometry y
          (actualOriginalCoverTensorDescend S hGeom s 0 (packZero f) (pc y)
            (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y ((0 : Fin 0 → X4) i))) = f y.val at hr
      have hVec : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y ((0 : Fin 0 → X4) i)) =
          (0 : Fin 0 → TangentSpace (𝓡 4) (pc y)) := Subsingleton.elim _ _
      rw [hVec] at hr
      exact hr.symm
  have weightedReadUniqueness {f : X4 → Ad} {w : X4 → ℝ} {r : P → ℝ} {t a : Core 2}
      (hw : ∀ y : Z, w y.val = r (pc y))
      (ht : ∀ p : P, p ∉ physSupport → t.val.val p = 0)
      (ha : ∀ p : P, p ∉ physSupport → a.val.val p = 0)
      (hReadT : ∀ y : Z, f y.val = C.fiberIsometry y (t.val.val (pc y) 0))
      (hReadA : ∀ y : Z, w y.val • f y.val = C.fiberIsometry y (a.val.val (pc y) 0)) :
      a.val.val = fun p => r p • t.val.val p := by
    funext p
    by_cases hp : p ∈ physSupport
    · obtain ⟨x,hx,hxp⟩ := hp
      let y : Z := ⟨x,hQZ hx⟩
      have hpEq : pc y = p := Subtype.ext hxp
      rw [← hpEq]
      apply ContinuousMultilinearMap.ext
      intro arg
      have harg : arg = 0 := Subsingleton.elim _ _
      rw [harg]
      change a.val.val (pc y) 0 = r (pc y) • t.val.val (pc y) 0
      apply (C.fiberIsometry y).injective
      rw [map_smul, ← hReadA y, ← hReadT y, hw y]
    · rw [ha p hp, ht p hp, smul_zero]
  run_tac liftM (recordBoundary "ACTUAL_ORDER_TWO_CORES_AND_SAME_NATIVE_TRACE_SUPPLY")

  refine ⟨O,hO,hzO,hC,hCZ,hCT,hDisjoint,?_⟩
  intro f v hf hv
  let fbar := sumDeck (Gamma := Gamma) f
  let vbar := sumDeck (Gamma := Gamma) v
  have hfbar : ContDiff ℝ ∞ fbar := sumDeck_smooth hf.1
  have hvbar : ContDiff ℝ ∞ vbar := sumDeck_smooth hv.1
  have hfSupp : tsupport fbar ⊆ Q := sumDeck_tsupport hC hf.2.2
  have hvSupp : tsupport vbar ⊆ Q := sumDeck_tsupport hC hv.2.2
  have hfEq (g : Gamma) (x : X4) : fbar (g.val.1 x) = g.val.2 (fbar x) :=
    sumDeck_equivariant (Gamma := Gamma) f g x
  have hvEq (g : Gamma) (x : X4) : vbar (g.val.1 x) = g.val.2 (vbar x) :=
    sumDeck_equivariant (Gamma := Gamma) v g x
  have hfOn : EqOn fbar f O := sumDeck_on_one_neighborhood hDisjoint hf.2.2
  have hvOn : EqOn vbar v O := sumDeck_on_one_neighborhood hDisjoint hv.2.2
  let fw := fun x => weightLift x • fbar x
  let vi := fun x => (weightLift x)⁻¹ • vbar x
  let vi2 := fun x => ((weightLift x)⁻¹)^2 • vbar x
  have hInv : ContDiffOn ℝ ∞ (fun x => (weightLift x)⁻¹) U :=
    hWeightSmooth.inv (fun x hx => (hLiftPos x hx).ne')
  have hInv2 : ContDiffOn ℝ ∞ (fun x => ((weightLift x)⁻¹)^2) U := hInv.pow 2
  have hFw := scalar_on_supported_test hUOpen hQU hQ.isClosed hWeightSmooth hfbar hfSupp
  have hVi := scalar_on_supported_test hUOpen hQU hQ.isClosed hInv hvbar hvSupp
  have hVi2 := scalar_on_supported_test hUOpen hQU hQ.isClosed hInv2 hvbar hvSupp
  have hFwEq := scalar_preserves_orbit_equivariance hWeightInv hfSupp hfEq
  have hViEq := scalar_preserves_orbit_equivariance (w := fun x => (weightLift x)⁻¹)
    (fun g x hx => congrArg Inv.inv (hWeightInv g x hx)) hvSupp hvEq
  have hVi2Eq := scalar_preserves_orbit_equivariance (w := fun x => ((weightLift x)⁻¹)^2)
    (fun g x hx => congrArg (fun w : ℝ => w⁻¹ ^ 2) (hWeightInv g x hx)) hvSupp hvEq
  obtain ⟨t,tSupp,tRead⟩ := makeCore fbar hfbar hfSupp hfEq
  obtain ⟨u,uSupp,uRead⟩ := makeCore vbar hvbar hvSupp hvEq
  obtain ⟨tw,twSupp,twRead⟩ := makeCore fw hFw.1 hFw.2 hFwEq
  obtain ⟨ui,uiSupp,uiRead⟩ := makeCore vi hVi.1 hVi.2 hViEq
  obtain ⟨ui2,ui2Supp,ui2Read⟩ := makeCore vi2 hVi2.1 hVi2.2 hVi2Eq
  have hTw : tw.val.val = fun p => S.weight p • t.val.val p :=
    weightedReadUniqueness hWeightRead tSupp twSupp tRead twRead
  have hUi : ui.val.val = fun p => (S.weight p)⁻¹ • u.val.val p :=
    weightedReadUniqueness (w := fun x => (weightLift x)⁻¹) (r := fun p => (S.weight p)⁻¹)
      (fun y => congrArg Inv.inv (hWeightRead y)) uSupp uiSupp uRead uiRead
  have hUi2 : ui2.val.val = fun p => ((S.weight p)⁻¹)^2 • u.val.val p :=
    weightedReadUniqueness (w := fun x => ((weightLift x)⁻¹)^2) (r := fun p => ((S.weight p)⁻¹)^2)
      (fun y => congrArg (fun w : ℝ => w⁻¹ ^ 2) (hWeightRead y))
      uSupp ui2Supp uRead ui2Read
  have hDouble : (fun p => S.weight p • ui2.val.val p) = fun p => (S.weight p)⁻¹ • u.val.val p := by
    funext p
    rw [hUi2]
    change S.weight p • (((S.weight p)⁻¹)^2 • u.val.val p) = _
    rw [smul_smul]
    congr 1
    field_simp [(hWeightPos p).ne']
  have hDeltaOne (c : Core 2) : MemLp (j0 (delta (orderOne c).val.val)) 2 S.measure := by
    rw [hOrderRead]
    exact hDeltaMem c
  have hGradOne (c : Core 2) : MemLp (j1 (orderOne c).val.val) 2 S.measure := by
    rw [hOrderRead]
    exact hGradMem c
  have hCompactOne (c : Core 2) (hc : ∀ q : P, q ∉ physSupport → c.val.val q = 0) :
      IsCompact (compactPart (orderOne c).val.val) := by
    rw [hOrderRead]
    exact hCompact c.val.val hc
  have hGreen :=
    OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint.the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity
      S hTan hGeom t.val.val u.val.val (orderOne tw) (orderOne ui)
      ((hOrderRead tw).trans hTw) ((hOrderRead ui).trans hUi)
      (hCompactOne tw twSupp) (hCompactOne ui uiSupp)
      ((hDeltaOne tw).mono_measure Measure.restrict_le_self)
      ((hGradOne tw).mono_measure Measure.restrict_le_self)
      ((hDeltaOne ui).mono_measure Measure.restrict_le_self)
      ((hGradOne ui).mono_measure Measure.restrict_le_self)
  run_tac liftM (recordBoundary "ORIGINAL_NATIVE_RECIPROCAL_GREEN_ON_THE_SAME_CORES")
  let pLeft (q : P) := inner ℝ (Nnative t.val.val q) (u.val.val q 0)
  let pRight (q : P) := inner ℝ (t.val.val q 0)
    (S.weight q • delta (fun p => (S.weight p)⁻¹ • u.val.val p) q 0)
  let zLeft (x : X4) := inner ℝ (L fbar x) (vbar x)
  let zRight (x : X4) := inner ℝ (fbar x) (reciprocal vbar x)
  let locLeft (x : X4) := inner ℝ (L f x) (v x)
  let locRight (x : X4) := inner ℝ (f x) (reciprocal v x)
  have hCheckGreen : Integrable pLeft S.measure ∧ Integrable pRight S.measure ∧
      (∫ q, pLeft q ∂S.measure) = ∫ q, pRight q ∂S.measure := hGreen
  have hNativeSupport :=
    (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
      S physSupport hClosed).1 t tSupp
  have hLeftZero (q : P) (hq : q ∉ ec.target) : pLeft q = 0 := by
    have hz' := hNativeSupport q (fun h => hq (hSupportTarget h))
    have hvzero := congrArg (fun d : ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q) => d 0) hz'
    change Nnative t.val.val q = 0 at hvzero
    simp only [pLeft, hvzero, inner_zero_left]
  have hRightZero (q : P) (hq : q ∉ ec.target) : pRight q = 0 := by
    simp only [pRight,tSupp q (fun h => hq (hSupportTarget h)),zero_apply,
      inner_zero_left]
  have hzLeftZero (x : X4) (hx : x ∉ W) : zLeft x = 0 := by
    simp only [zLeft,show vbar x = 0 from sumDeck_zero_off_open_union hv.2.2 hx,inner_zero_right]
  have hzRightZero (x : X4) (hx : x ∉ W) : zRight x = 0 := by
    simp only [zRight,show fbar x = 0 from sumDeck_zero_off_open_union hf.2.2 hx,inner_zero_left]
  have hLRead (y : Z) : L fbar y.val = C.fiberIsometry y (Nnative t.val.val (pc y)) :=
    hNative t.val.val fbar t.val.property.1 hfbar.contDiffOn tRead y
  have hRRead (y : Z) :
      C.fiberIsometry y (S.weight (pc y) • delta (fun p => (S.weight p)⁻¹ • u.val.val p) (pc y) 0) =
        reciprocal vbar y.val := by
    have he : L vi2 y.val = C.fiberIsometry y (Nnative ui2.val.val (pc y)) :=
      hNative ui2.val.val vi2 ui2.val.property.1 hVi2.1.contDiffOn ui2Read y
    have hCancel : (S.weight (pc y)) ^ 2 * (S.weight (pc y))⁻¹ = S.weight (pc y) := by
      field_simp [(hWeightPos (pc y)).ne']
    change _ = (weightLift y.val) ^ 2 • L vi2 y.val
    rw [hWeightRead y,he]
    simp only [Nnative,hDouble,map_smul,smul_smul]
    let value := C.fiberIsometry y (delta (fun p => (S.weight p)⁻¹ • u.val.val p) (pc y) 0)
    change S.weight (pc y) • value = ((S.weight (pc y))^2 * (S.weight (pc y))⁻¹) • value
    exact congrArg (fun r : ℝ => r • value) hCancel.symm
  have hPullL (y : Z) : pLeft (pc y) = zLeft y.val := by
    change inner ℝ (Nnative t.val.val (pc y)) (u.val.val (pc y) 0) =
      inner ℝ (L fbar y.val) (vbar y.val)
    rw [hLRead y, uRead y]
    exact ((C.fiberIsometry y).inner_map_map _ _).symm
  have hPullR (y : Z) : pRight (pc y) = zRight y.val := by
    change inner ℝ (t.val.val (pc y) 0) _ = inner ℝ (fbar y.val) (reciprocal vbar y.val)
    rw [tRead y, ← hRRead y]
    exact ((C.fiberIsometry y).inner_map_map _ _).symm
  have hVolL := transfer_original_restricted_pairing hZOpen.measurableSet hPhi hInc
    hCheckGreen.1 hLeftZero hzLeftZero hPullL
  have hVolR := transfer_original_restricted_pairing hZOpen.measurableSet hPhi hInc
    hCheckGreen.2.1 hRightZero hzRightZero hPullR
  have hGreenW : (∫ x, zLeft x ∂mW) = ∫ x, zRight x ∂mW :=
    hVolL.symm.trans (hCheckGreen.2.2.trans hVolR)
  run_tac liftM (recordBoundary "NATIVE_PAIRINGS_READ_AS_THE_LITERAL_PRIMAL_AND_RECIPROCAL_COVER_OPERATORS")

  have hOpSmooth (r : X4 → Ad) (hr : ContDiff ℝ ∞ r) : ContDiffOn ℝ ∞ (L r) U :=
    (hOperator r hr).1
  have hOpCov (r : X4 → Ad) (hr : ContDiff ℝ ∞ r)
      (he : ∀ g : Gamma, ∀ x, r (g.val.1 x) = g.val.2 (r x)) (g : Gamma) (x : X4) (hx : x ∈ U) :
      L r (g.val.1 x) = g.val.2 (L r x) := by
    have hFixed : action g r = r := by
      funext y
      have hy := he g (g.val.1.symm y)
      rw [g.val.1.apply_symm_apply] at hy
      exact hy.symm
    have hCov := (hOperator r hr).2.2 g (g.val.1 x) (hMaps g hx)
    change L (action g r) (g.val.1 x) = g.val.2 (L r (g.val.1.symm (g.val.1 x))) at hCov
    rw [hFixed, g.val.1.symm_apply_apply] at hCov
    exact hCov
  let v0 := fun x => ((weightLift x)⁻¹)^2 • v x
  have hv0 := scalar_on_supported_test hUOpen hQU hQ.isClosed hInv2 hv.1 (hv.2.2.trans hOQ)
  have hLocalF (x : X4) (hx : x ∈ O) : L fbar x = L f x := by
    apply local_operator_germ
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hfOn hy
  have hLocalV (x : X4) (hx : x ∈ O) : L vi2 x = L v0 x := by
    apply local_operator_germ
    filter_upwards [hO.mem_nhds hx] with y hy
    change ((weightLift y)⁻¹)^2 • vbar y = ((weightLift y)⁻¹)^2 • v y
    rw [hvOn hy]
  have hTranslateL (g : Gamma) (x : X4) (hx : x ∈ O) :
      zLeft (g.val.1 x) = locLeft x := by
    change inner ℝ (L fbar (g.val.1 x)) (vbar (g.val.1 x)) = inner ℝ (L f x) (v x)
    rw [hOpCov fbar hfbar hfEq g x (hQU (hOQ hx)), hvEq g x, hLocalF x hx, hvOn hx]
    exact g.val.2.inner_map_map _ _
  have hTranslateR (g : Gamma) (x : X4) (hx : x ∈ O) :
      zRight (g.val.1 x) = locRight x := by
    change inner ℝ (fbar (g.val.1 x)) ((weightLift (g.val.1 x)) ^ 2 • L vi2 (g.val.1 x)) =
      inner ℝ (f x) ((weightLift x)^2 • L v0 x)
    rw [hfEq g x, hfOn hx, hWeightInv g x (hOQ hx),
      hOpCov vi2 hVi2.1 hVi2Eq g x (hQU (hOQ hx)), hLocalV x hx,
      ← map_smul]
    exact g.val.2.inner_map_map _ _
  have hCL : ContinuousOn zLeft U :=
    (hOpSmooth fbar hfbar).continuousOn.inner hvbar.continuous.continuousOn
  have hCR : ContinuousOn zRight U :=
    hfbar.continuous.continuousOn.inner
      ((hWeightSmooth.pow 2).continuousOn.smul (hOpSmooth vi2 hVi2.1).continuousOn)
  have hClocL : ContinuousOn locLeft U :=
    (hOpSmooth f hf.1).continuousOn.inner hv.1.continuous.continuousOn
  have hClocR : ContinuousOn locRight U :=
    hf.1.continuous.continuousOn.inner
      ((hWeightSmooth.pow 2).continuousOn.smul (hOpSmooth v0 hv0.1).continuousOn)
  have hIntL : Integrable zLeft mW :=
    current_weighted_measure_integrable hQ hWQ hRho.continuous (fun x => (hPosRho x).le) (hCL.mono hQU)
  have hIntR : Integrable zRight mW :=
    current_weighted_measure_integrable hQ hWQ hRho.continuous (fun x => (hPosRho x).le) (hCR.mono hQU)
  have hIntLocL : Integrable locLeft mO :=
    current_weighted_measure_integrable hQ hOQ hRho.continuous (fun x => (hPosRho x).le) (hClocL.mono hQU)
  have hIntLocR : Integrable locRight mO :=
    current_weighted_measure_integrable hQ hOQ hRho.continuous (fun x => (hPosRho x).le) (hClocR.mono hQU)
  have hFoldLeft := finite_orbit_integral_folds hO hSep hMRW (fun g => (hTransport g).2.2) hIntL hTranslateL
  have hFoldRight := finite_orbit_integral_folds hO hSep hMRW (fun g => (hTransport g).2.2) hIntR hTranslateR
  have hCard : (Fintype.card Gamma : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hMRO] at hFoldLeft hFoldRight
  exact ⟨hIntLocL,hIntLocR,mul_left_cancel₀ hCard (hFoldLeft.symm.trans (hGreenW.trans hFoldRight))⟩

run_cmd recordBoundary "EXACT_LOCAL_OFF_AXIS_PHYSICAL_GREEN_PAIRING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing
