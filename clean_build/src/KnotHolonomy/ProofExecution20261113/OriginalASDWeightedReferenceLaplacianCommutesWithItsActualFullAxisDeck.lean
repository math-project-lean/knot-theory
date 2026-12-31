import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1170:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_37dd1288c2af_B1170_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1
private abbrev Deck := (X4 ≃ₗᵢ[ℝ] X4) × (Ad ≃ₗᵢ[ℝ] Ad)

private abbrev action {Gamma : Subgroup Deck} (g : Gamma) (f : X4 → Ad) : X4 → Ad :=
  fun x => g.val.2 (f (g.val.1.symm x))

private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem gram_inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (@Inv.inv Mat4 Matrix.inv (G x)) i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

private theorem direction_smooth (f : X4 → Ad) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem local_operator_smooth {U : Set X4} {gram : X4 → Mat4}
    {lower : Fin 4 → X4 → EndAd} {zero : X4 → EndAd}
    (hgram : ContDiffOn ℝ ∞ gram U) (hpos : ∀ x ∈ U, Matrix.PosDef (gram x))
    (hlower : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hzero : ContDiffOn ℝ ∞ zero U)
    {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (localOperator gram lower zero f) U := by
  have hentry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram x i j) U := by
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hgram i)) j
  have hinv (i j : Fin 4) : ContDiffOn ℝ ∞
      (fun x => (@Inv.inv Mat4 Matrix.inv (gram x)) i j) U :=
    gram_inverse_entry_smooth hentry (fun x hx =>
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hpos x hx).isUnit)) i j
  have hPrincipal : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
      (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) U := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (hinv i j).smul
      (direction_smooth (fun y => fderiv ℝ f y (axis j)) (direction_smooth f hf j) i).contDiffOn
  have hLower : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) U :=
    ContDiffOn.sum fun i _ => (hlower i).clm_apply (direction_smooth f hf i).contDiffOn
  exact (hPrincipal.neg.add hLower).add (hzero.clm_apply hf.contDiffOn)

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

private theorem local_operator_support (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) :
    tsupport (localOperator gram lower zero f) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx ((local_operator_germ gram lower zero he).trans (by simp [localOperator]))

run_cmd recordBoundary "SAME_OPERATOR_LOCALITY_INVERSE_GRAM_AND_SUPPORT"

private theorem action_smooth {Gamma : Subgroup Deck} (g : Gamma) {f : X4 → Ad}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (action g f) :=
  g.val.2.contDiff.comp (hf.comp g.val.1.symm.contDiff)

private theorem free_germ_test {Gamma : Subgroup Deck} [Fintype Gamma]
    (U : Set X4) (hU : IsOpen U)
    (hmaps : ∀ d : Gamma, MapsTo (d.val.1 : X4 → X4) U U)
    (f : X4 → Ad) (hf : ContDiff ℝ ∞ f) (x : X4) (hx : x ∈ U)
    (hfree : ∀ g : Gamma, g.val.1 x = x → g = 1) :
    ∃ theta : X4 → Ad, ContDiff ℝ ∞ theta ∧ HasCompactSupport theta ∧ tsupport theta ⊆ U ∧
      (∀ g : Gamma, action g theta = theta) ∧ theta =ᶠ[𝓝 x] f := by
  classical
  let Ex : Set X4 := (fun g : Gamma => g.val.1.symm x) '' {g : Gamma | g ≠ 1}
  have hEx : Ex.Finite := (Set.toFinite {g : Gamma | g ≠ 1}).image _
  have hxEx : x ∉ Ex := by
    rintro ⟨g, hg, he⟩
    have hp : g.val.1 x = x :=
      (congrArg g.val.1 he.symm).trans (g.val.1.apply_symm_apply x)
    exact hg (hfree g hp)
  have hOpen : IsOpen (U \ Ex) := hU.sdiff hEx.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen x ⟨hx, hxEx⟩
  let bump : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hclosed : Metric.closedBall x (r / 2) ⊆ U \ Ex :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  let w : X4 → Ad := fun y => bump y • f y
  let theta : X4 → Ad := fun y => ∑ g : Gamma, action g w y
  let Q : Set X4 := ⋃ g : Gamma, g.val.1 '' Metric.closedBall x (r / 2)
  have hQ : IsCompact Q :=
    isCompact_iUnion fun g : Gamma => (isCompact_closedBall x (r / 2)).image g.val.1.continuous
  have hQU : Q ⊆ U := by
    intro y hy
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
    obtain ⟨a, ha, rfl⟩ := hg
    exact hmaps g (hclosed ha).1
  have hthetaQ : tsupport theta ⊆ Q := by
    apply closure_minimal ?_ hQ.isClosed
    intro y hy
    by_contra h
    have hz (g : Gamma) : action g w y = 0 := by
      have ht : g.val.1.symm y ∉ tsupport (bump : X4 → ℝ) := by
        intro hw
        rw [bump.tsupport_eq] at hw
        exact h (Set.mem_iUnion.mpr ⟨g, g.val.1.symm y, hw, g.val.1.apply_symm_apply y⟩)
      simp only [action, w, image_eq_zero_of_notMem_tsupport ht, zero_smul, map_zero]
    exact hy (by simp only [theta, hz, Finset.sum_const_zero])
  refine ⟨theta, ContDiff.sum (fun g : Gamma => fun _ => action_smooth g (bump.contDiff.smul hf)),
    hQ.of_isClosed_subset (isClosed_tsupport _) hthetaQ, hthetaQ.trans hQU, ?_, ?_⟩
  · intro g
    funext y
    change g.val.2 (∑ h : Gamma, action h w (g.val.1.symm y)) = ∑ h : Gamma, action h w y
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    rfl
  · have hVan (g : Gamma) (hg : g ≠ 1) :
        ∀ᶠ y in 𝓝 x, action g w y = 0 := by
      have hc : g.val.1.symm x ∉ tsupport (bump : X4 → ℝ) := by
        intro hy
        rw [bump.tsupport_eq] at hy
        exact (hclosed hy).2 ⟨g, hg, rfl⟩
      have hh : ∀ᶠ y in 𝓝 x, g.val.1.symm y ∉ tsupport (bump : X4 → ℝ) :=
        g.val.1.symm.continuous.continuousAt.tendsto
          ((isClosed_tsupport (bump : X4 → ℝ)).isOpen_compl.mem_nhds hc)
      filter_upwards [hh] with y hy
      simp only [action, w, image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero]
    have hVanAll : ∀ᶠ y in 𝓝 x, ∀ g : Gamma, g ≠ 1 → action g w y = 0 := by
      rw [Filter.eventually_all]
      intro g
      by_cases hg : g = 1
      · exact Eventually.of_forall (fun _ hn => (hn hg).elim)
      · exact (hVan g hg).mono (fun _ hy _ => hy)
    filter_upwards [hVanAll, bump.eventuallyEq_one] with y hy hb
    change ∑ g : Gamma, action g w y = f y
    rw [Finset.sum_eq_single (1 : Gamma) (fun g _ hg => hy g hg) (fun h => (h (Finset.mem_univ _)).elim)]
    change bump y • f y = f y
    rw [show bump y = 1 from hb, one_smul]

private theorem shift_free_germ {Gamma : Subgroup Deck} {theta f : X4 → Ad} {x : X4}
    (g : Gamma) (hfixed : action g theta = theta)
    (hGerm : theta =ᶠ[𝓝 (g.val.1.symm x)] f) : theta =ᶠ[𝓝 x] action g f := by
  have ha := hGerm.comp_tendsto (g.val.1.symm.continuous.continuousAt (x := x))
  filter_upwards [ha] with y hy
  rw [← congrFun hfixed y]
  exact congrArg g.val.2 hy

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

private theorem value_transport {P : Type*} {F : P → Type*}
    (f : ∀ p, F p) {p q : P} (h : p = q) : (h ▸ f p) = f q := by
  cases h
  rfl

run_cmd recordBoundary "ACTUAL_FREE_ORBIT_BUMP_AND_SAME_SCALAR_TENSOR_GERM"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_weighted_scalar_local_operator_is_deck_equivariant_at_every_point_of_the_cover :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (_hGeom : S.GeometryConditions)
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
      ∀ (f : V → ad), ContDiff ℝ ∞ f →
        ContDiffOn ℝ ∞ (Pcover f) U ∧ tsupport (Pcover f) ⊆ tsupport f ∧
        ∀ (h : Gamma) x, x ∈ U → Pcover (act h f) x = act h (Pcover f) x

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
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc (z : Z) := ASDAdjoint.coverPoint ν C.chart z
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  let Nnative (T : ASDAdjoint.CovariantTensor S.bundle 0) (q : P) :=
    ((S.weight q)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun y => S.weight y • T y) q 0
  dsimp only
  intro Gamma _ hMaps hFromDeck hToDeck hFree gram lower zero hgram hpos hlower hzero hNative f hf
  let L := localOperator gram lower zero
  have hOpen : IsOpen U := C.uniformizing_open
  have hSmooth {v : X4 → Ad} (hv : ContDiff ℝ ∞ v) : ContDiffOn ℝ ∞ (L v) U :=
    local_operator_smooth hgram hpos hlower hzero hv
  have hOff (h : Gamma) (z : Z) : L (action h f) z.val = action h (L f) z.val := by
    obtain ⟨j, hjBase, hjFiber⟩ := hFromDeck h
    let x := h.val.1.symm z.val
    have hx : x ∈ U := hMaps h⁻¹ z.property.1
    have hDeckX : z.val = ASDAdjoint.deckCoordinates ν j x :=
      (h.val.1.apply_symm_apply z.val).symm.trans (hjBase x)
    have hBase : phi z.val = phi x := by
      rw [hDeckX]
      exact C.deck_base j x hx
    have hxOff : phi x ∉ Set.range (Completion.surfaceMap d) := by
      intro hs
      apply z.property.2
      change phi z.val ∈ _
      rw [hBase]
      exact hs
    let w : Z := ⟨x, hx, hxOff⟩
    have hPoint : pc z = pc w := Subtype.ext hBase
    obtain ⟨theta, htheta, hthetaK, hthetaU, hFixed, hGerm⟩ :=
      free_germ_test U hOpen hMaps f hf x hx (hFree w)
    have hGermAtZ : theta =ᶠ[𝓝 z.val] action h f := shift_free_germ h (hFixed h) hGerm
    have hPackedDeck (l : ℤ) (y : X4) (v : Fin 0 → X4) :
        packZero theta (ASDAdjoint.deckCoordinates ν l y)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν l) y (v o)) =
          C.isotropy l (packZero theta y v) := by
      obtain ⟨g, hgBase, hgFiber⟩ := hToDeck l
      have he := congrFun (hFixed g) (g.val.1 y)
      change g.val.2 (theta (g.val.1.symm (g.val.1 y))) = theta (g.val.1 y) at he
      rw [g.val.1.symm_apply_apply, hgBase, hgFiber] at he
      exact he.symm
    have hPackedK : HasCompactSupport (packZero theta) :=
      hthetaK.of_isClosed_subset (isClosed_tsupport _) (pack_support theta)
    let T := actualOriginalCoverTensorDescend S hGeom s 0 (packZero theta)
    obtain ⟨_, _, hTsmooth, _, hRead⟩ :=
      OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s (packZero theta) (pack_smooth htheta) hPackedK
          ((pack_support theta).trans hthetaU) hPackedDeck
    have hThetaRead (y : Z) : theta y.val = C.fiberIsometry y (T (pc y) 0) := by
      have he := hRead y (0 : Fin 0 → X4)
      have hvec : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y ((0 : Fin 0 → X4) i)) = 0 :=
        Subsingleton.elim _ _
      rw [hvec] at he
      exact he.symm
    have hNativeRead (y : Z) : L theta y.val = C.fiberIsometry y (Nnative T (pc y)) :=
      hNative T theta hTsmooth htheta.contDiffOn hThetaRead y
    have hFiber := C.deck_fibers j w z hDeckX hPoint (Nnative T (pc w))
    have hCast : (hPoint.symm ▸ Nnative T (pc w)) = Nnative T (pc z) :=
      value_transport (Nnative T) hPoint.symm
    rw [hCast] at hFiber
    have hGermRead : L theta w.val = L f w.val :=
      local_operator_germ gram lower zero hGerm
    run_tac liftM (recordBoundary "SAME_NATIVE_FIBER_AND_BOTH_ACTUAL_GERMS")
    calc
      L (action h f) z.val = L theta z.val := (local_operator_germ gram lower zero hGermAtZ).symm
      _ = C.fiberIsometry z (Nnative T (pc z)) := hNativeRead z
      _ = C.isotropy j (C.fiberIsometry w (Nnative T (pc w))) := hFiber
      _ = h.val.2 (L f w.val) := by rw [hjFiber, ← hNativeRead w, hGermRead]
  refine ⟨hSmooth hf, local_operator_support gram lower zero f, ?_⟩
  intro h x hx
  have hLeft : ContinuousOn (L (action h f)) U := (hSmooth (action_smooth h hf)).continuousOn
  have hRight : ContinuousOn (action h (L f)) U :=
    h.val.2.continuous.comp_continuousOn ((hSmooth hf).continuousOn.comp
      h.val.1.symm.continuous.continuousOn (hMaps h⁻¹))
  have heq : EqOn (L (action h f)) (action h (L f)) (ASDAdjoint.OffAxisSource (G := G) ν C.chart) :=
    fun y hy => hOff h ⟨y, hy⟩
  exact (heq.of_subset_closure hLeft hRight (fun _ hy => hy.1)
    (actual_full_source_subset_closure_off_axis ν C.chart)) hx

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
