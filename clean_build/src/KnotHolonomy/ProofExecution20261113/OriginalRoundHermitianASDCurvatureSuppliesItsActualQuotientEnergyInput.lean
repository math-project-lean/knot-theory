import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open Set Filter Function Manifold Bundle MeasureTheory Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
  _root_.Topology Bundle MeasureTheory ENNReal ComplexConjugate

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput

universe u

private abbrev S := S4StereographicMetric.S4
private abbrev F := ASDSectors.SU2Model
private abbrev I := 𝓡 4
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private abbrev SmoothSection (E : ASDSectors.NativeSU2Bundle.{u} S) (s : (p : S) → E.Fiber p) :=
  ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p))

private abbrev PreservesHermitian (E : ASDSectors.NativeSU2Bundle.{u} S)
    (A : CovariantDerivative I F E.Fiber) : Prop :=
  ∀ (s t : (p : S) → E.Fiber p), SmoothSection E s → SmoothSection E t →
    ∀ (p : S) (v : TangentSpace I p),
      mvfderiv I (fun q => inner ℂ (s q) (t q)) p v =
        inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)

private abbrev ChartIsometry (E : ASDSectors.NativeSU2Bundle.{u} S) : Prop :=
  ∀ (a p : S) (_hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : E.Fiber p),
    let read := (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
    inner ℂ (read v) (read w) = inner ℂ v w

private theorem core_chart_isometry (E : ASDSectors.NativeSU2Bundle.{0} S)
    (Z : VectorBundleCore ℂ S F Bool)
    (hFiber : E.Fiber = Z.Fiber)
    (hTopology : HEq E.totalTopology Z.toTopologicalSpace)
    (hBundle : HEq E.fiberBundle Z.fiberBundle)
    (hComplex : HEq E.complexVectorBundle Z.vectorBundle)
    (hNorm : ∀ p : S, HEq (E.normedFiber p) (inferInstance : NormedAddCommGroup F))
    (hHerm : ∀ p : S, HEq (E.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F))
    (hTransition : ∀ i j p (v w : F),
      inner ℂ (Z.coordChange i j p v) (Z.coordChange i j p w) = inner ℂ v w) :
    ChartIsometry E := by
  rcases E with @⟨fiber, nNorm, nHerm, nRealNorm, nTower, nTopology, nBundle, nComplex, nReal,
    nSmooth, nNormSmooth, nDet, nDetNonzero, nDetNorm, nDetSmooth⟩
  dsimp only at hFiber hTopology hBundle hComplex hNorm hHerm
  subst fiber
  have hNormFamily : nNorm = (fun _ : S => inferInstanceAs (NormedAddCommGroup F)) :=
    funext fun p => eq_of_heq (hNorm p)
  subst nNorm
  have hHermFamily : nHerm = (fun _ : S => inferInstanceAs (InnerProductSpace ℂ F)) :=
    funext fun p => eq_of_heq (hHerm p)
  subst nHerm
  have hTop : nTopology = Z.toTopologicalSpace := eq_of_heq hTopology
  subst nTopology
  have hFib : nBundle = Z.fiberBundle := eq_of_heq hBundle
  subst nBundle
  have hComplexBundle : nComplex = Z.vectorBundle := eq_of_heq hComplex
  subst nComplex
  intro a p hp v w
  change p ∈ (trivializationAt F Z.Fiber a).baseSet at hp
  let r := (trivializationAt F Z.Fiber a).continuousLinearMapAt ℂ p
  have hr : r = Z.coordChange (Z.indexAt p) (Z.indexAt a) p :=
    Z.trivializationAt_continuousLinearMapAt hp
  have hModel : inner ℂ (r v) (r w) = inner ℂ (show F from v) (show F from w) := by
    rw [hr]
    exact hTransition (Z.indexAt p) (Z.indexAt a) p v w
  exact hModel

private theorem selected_core_chart_isometry (E : ASDSectors.NativeSU2Bundle.{0} S)
    (Zℝ : VectorBundleCore ℝ S F Bool) (Zℂ : VectorBundleCore ℂ S F Bool)
    (hCore : Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore)
    (hFiber : E.Fiber = Zℝ.Fiber)
    (hTopology : HEq E.totalTopology Zℝ.toTopologicalSpace)
    (hBundle : HEq E.fiberBundle Zℝ.fiberBundle)
    (hComplex : HEq E.complexVectorBundle Zℂ.vectorBundle)
    (hNorm : ∀ p : S, HEq (E.normedFiber p) (inferInstance : NormedAddCommGroup F))
    (hHerm : ∀ p : S, HEq (E.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F))
    (hTransition : ∀ i j p (v w : F),
      inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = inner ℂ v w) :
    ChartIsometry E := by
  have hTopologyCore : HEq Zℝ.toTopologicalSpace Zℂ.toTopologicalSpace := by
    change HEq Zℝ.toFiberBundleCore.toTopologicalSpace Zℂ.toFiberBundleCore.toTopologicalSpace
    rw [hCore]
  have hBundleCore : HEq Zℝ.fiberBundle Zℂ.fiberBundle := by
    change HEq Zℝ.toFiberBundleCore.fiberBundle Zℂ.toFiberBundleCore.fiberBundle
    rw [hCore]
  exact core_chart_isometry E Zℂ hFiber (hTopology.trans hTopologyCore)
    (hBundle.trans hBundleCore) hComplex hNorm hHerm hTransition

open private globalize_original_section frame_column_smooth
  from KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates

private theorem gamma_skew (E : ASDSectors.NativeSU2Bundle.{u} S)
    (A : CovariantDerivative I F E.Fiber) (hHerm : PreservesHermitian E A)
    (hChart : ChartIsometry E) (a p : S)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v : TangentSpace I p) :
    (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v).conjTranspose =
      -S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let s (i : Fin 2) (q : S) := e.symmL ℂ q (b i)
  have hLocal (i : Fin 2) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => Bundle.TotalSpace.mk' F q (s i q)) e.baseSet :=
    frame_column_smooth E a i
  have hLocalAt (i : Fin 2) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => Bundle.TotalSpace.mk' F q (s i q)) p :=
    ((hLocal i p hp).contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt (by simp)
  ext i j
  obtain ⟨sI, hsI, hGermI⟩ :=
    globalize_original_section E e.baseSet e.open_baseSet (s i) (hLocal i) p hp
  obtain ⟨sJ, hsJ, hGermJ⟩ :=
    globalize_original_section E e.baseSet e.open_baseSet (s j) (hLocal j) p hp
  have hAeqI : A sI p = A (s i) p :=
    A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hsI.contMDiffAt.mdifferentiableAt (by simp)) (hLocalAt i) Filter.univ_mem hGermI
  have hAeqJ : A sJ p = A (s j) p :=
    A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hsJ.contMDiffAt.mdifferentiableAt (by simp)) (hLocalAt j) Filter.univ_mem hGermJ
  have hRead (q : S) (hq : q ∈ e.baseSet) (k : Fin 2) :
      e.continuousLinearMapAt ℂ q (s k q) = b k := by
    exact e.continuousLinearMapAt_symmL hq (b k)
  have hInnerGerm : (fun q => inner ℂ (sI q) (sJ q)) =ᶠ[𝓝 p]
      (fun _ => inner ℂ (b i) (b j)) := by
    filter_upwards [hGermI, hGermJ, e.open_baseSet.mem_nhds hp] with q hi hj hq
    rw [hi, hj, ← hChart a q hq, hRead q hq i, hRead q hq j]
  have hD := hHerm sI sJ hsI hsJ p v
  have hd : mvfderiv I (fun q => inner ℂ (sI q) (sJ q)) p v = 0 := by
    change (mfderiv I 𝓘(ℝ, ℂ) (fun q => inner ℂ (sI q) (sJ q)) p) v = 0
    rw [hInnerGerm.mfderiv_eq, mfderiv_const]
    rfl
  rw [hd, hAeqI, hAeqJ, hGermI.self_of_nhds, hGermJ.self_of_nhds,
    ← hChart a p hp, ← hChart a p hp, hRead p hp i, hRead p hp j] at hD
  have hLeft (x : F) : inner ℂ x (b j) = star (x j) := by
    rw [← inner_conj_symm (𝕜 := ℂ) x (b j), EuclideanSpace.basisFun_inner]
    rfl
  rw [hLeft, EuclideanSpace.basisFun_inner] at hD
  exact eq_neg_of_add_eq_zero_left hD.symm

private theorem mvfderiv_skew {g : S → M} {p : S}
    (hg : MDifferentiableAt I 𝓘(ℝ, M) g p) (hSkew : ∀ᶠ q in 𝓝 p, (g q).conjTranspose = -g q)
    (v : TangentSpace I p) : (mvfderiv I g p v).conjTranspose = -mvfderiv I g p v := by
  let H : M →L[ℝ] M := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
  have hH : MDifferentiableAt 𝓘(ℝ, M) 𝓘(ℝ, M) H (g p) :=
    H.differentiableAt.mdifferentiableAt
  have hComposed : mvfderiv I (H ∘ g) p v = H (mvfderiv I g p v) := by
    rw [mvfderiv_comp_apply p hH hg, mvfderiv_eq_fderiv, H.fderiv]
    rfl
  have heq : (H ∘ g) =ᶠ[𝓝 p] (fun q => -g q) := hSkew
  have hd : mvfderiv I (H ∘ g) p = mvfderiv I (fun q => -g q) p := heq.mfderiv_eq
  rw [mvfderiv_fun_neg] at hd
  exact hComposed.symm.trans (DFunLike.congr_fun hd v)

private theorem gamma_along_derivative_skew
    (E : ASDSectors.NativeSU2Bundle.{u} S) (A : CovariantDerivative I F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hHerm : PreservesHermitian E A)
    (hChart : ChartIsometry E) (a p : S)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : TangentSpace I p) :
    (mvfderiv I (fun q => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q
      (FiberBundle.extend S4StereographicMetric.E4 w q)) p v).conjTranspose =
      -mvfderiv I (fun q => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q
        (FiberBundle.extend S4StereographicMetric.E4 w q)) p v := by
  apply mvfderiv_skew
  · let y (q : S) : TangentBundle I S := ⟨q, FiberBundle.extend S4StereographicMetric.E4 w q⟩
    have hy : MDifferentiableAt I I.tangent y p :=
      FiberBundle.mdifferentiableAt_extend I S4StereographicMetric.E4 w
    let base := (S4LocalTwistedCharts.fundamentalChart E a).baseSet
    let U := (fun t : TangentBundle I S => t.proj) ⁻¹' base
    have hOpen : IsOpen U := (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet.preimage
      (FiberBundle.continuous_proj S4StereographicMetric.E4 (TangentSpace I : S → Type))
    have hg := (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a
      (y p) hp).contMDiffAt (hOpen.mem_nhds hp)
    exact (hg.mdifferentiableAt (by simp)).comp p hy
  · filter_upwards [(S4LocalTwistedCharts.fundamentalChart E a).open_baseSet.mem_nhds hp]
      with q hq
    exact gamma_skew E A hHerm hChart a q hq _

private theorem actual_curvature_skew
    (E : ASDSectors.NativeSU2Bundle.{u} S)
    (A : CovariantDerivative I F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S → ℂ) (s : (q : S) → E.Fiber q),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ f → SmoothSection E s →
      ∀ (q : S) (v : TangentSpace I q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv I f q v) • s q)
    (hHerm : PreservesHermitian E A) (hChart : ChartIsometry E)
    (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : TangentSpace I p) :
    let K := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
      (exteriorPower.ιMulti ℝ 2 ![v, w])
    K.conjTranspose = -K := by
  dsimp only
  let X := FiberBundle.extend S4StereographicMetric.E4 v
  let Y := FiberBundle.extend S4StereographicMetric.E4 w
  let gamma := fun (Z : (q : S) → TangentSpace I q) (q : S) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (Z q)
  have hCartan := (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
    E A hA hC a p hp).1 v w
  change _ = mvfderiv I (gamma Y) p (X p) - mvfderiv I (gamma X) p (Y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p (_root_.VectorField.mlieBracket I X Y p) +
    gamma X p * gamma Y p - gamma Y p * gamma X p at hCartan
  rw [hCartan]
  have hX : (gamma X p).conjTranspose = -gamma X p := gamma_skew E A hHerm hChart a p hp _
  have hY : (gamma Y p).conjTranspose = -gamma Y p := gamma_skew E A hHerm hChart a p hp _
  have hBracket := gamma_skew E A hHerm hChart a p hp (_root_.VectorField.mlieBracket I X Y p)
  have hDX : (mvfderiv I (gamma X) p (Y p)).conjTranspose = -mvfderiv I (gamma X) p (Y p) :=
    gamma_along_derivative_skew E A hA hHerm hChart a p hp (Y p) v
  have hDY : (mvfderiv I (gamma Y) p (X p)).conjTranspose = -mvfderiv I (gamma Y) p (X p) :=
    gamma_along_derivative_skew E A hA hHerm hChart a p hp (X p) w
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    hX, hY, hDX, hDY, hBracket, neg_mul_neg]
  abel
def ExpectedWholeB2525 : Prop :=
    ∀ (E : ASDSectors.NativeSU2Bundle.{0} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ)
      (s : (p : S4StereographicMetric.S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
      ∀ (p : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • s q) p v = f p • A s p v + mvfderiv (𝓡 4) f p v • s p),
    let S := S4StereographicMetric.S4
    let Vec := fun p : S => TangentSpace (𝓡 4) p
    let curv := fun (a p : S)
      (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v w : Vec p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v, w])
    ∀ (Zℝ : VectorBundleCore ℝ S ASDSectors.SU2Model Bool)
      (Zℂ : VectorBundleCore ℂ S ASDSectors.SU2Model Bool),
      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore →
      E.Fiber = Zℝ.Fiber →
      HEq E.totalTopology Zℝ.toTopologicalSpace →
      HEq E.fiberBundle Zℝ.fiberBundle →
      HEq E.complexVectorBundle Zℂ.vectorBundle →
      (∀ p : S, HEq (E.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
      (∀ p : S, HEq (E.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
      (∀ i j p (v w : ASDSectors.SU2Model),
        inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = inner ℂ v w) →
      (∀ (s t : (p : S) → E.Fiber p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p)) →
        ∀ (p : S) (v : Vec p), mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
    ∀ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (e : Fin 4 → Vec p), upWedge p e = (2 : ℂ) * Matrix.trace
          (curv a p hp (e 0) (e 1) * curv a p hp (e 2) (e 3) -
            curv a p hp (e 0) (e 2) * curv a p hp (e 1) (e 3) +
            curv a p hp (e 0) (e 3) * curv a p hp (e 1) (e 2))) →
      (∀ (p : S) (e : Fin 4 → Vec p),
        upWedge p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * upDensity p) →
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
      letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
      letI : BorelSpace S := S4RoundVolume.borelSpace
      let μ := S4RoundVolume.roundVolume
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : Vec p), (curv a p hp v w).conjTranspose = -curv a p hp v w) ∧
      ∃ energyUp : S → ℝ,
        Continuous energyUp ∧
        (∀ p, 0 ≤ energyUp p ∧ upDensity p = ((2 * energyUp p : ℝ) : ℂ)) ∧
        (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
          (b : Basis (Fin 4) ℝ (Vec p)),
          (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
          energyUp p = ∑ j : Fin 6, S4StereographicMetric.physicalFiberSquare
            (curv a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) ∧
        (∀ p, energyUp p = 0 ↔
          ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0) ∧
        (∫ p, energyUp p ∂μ) =
          (4 * Real.pi ^ 2) * ((∫ p, upDensity p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re ∧
        Integrable energyUp μ ∧
        ((∫ p, energyUp p ∂μ) = 0 ↔
          ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0)

/-- A metric-compatible connection on the selected unitary core supplies its original
round ASD curvature energy, with the same chart reads and wedge normalization. -/
theorem the_same_round_hermitian_asd_curvature_supplies_its_actual_quotient_energy_input :
    ExpectedWholeB2525 := by
  intro E A hA hC S Vec curv Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner
    hTransition hHerm upWedge upDensity hUpWedge hUpDensity hASD μ
  have hChart :=
    selected_core_chart_isometry E Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner
      hTransition
  have hSkew (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (v w : Vec p) : (curv a p hp v w).conjTranspose = -curv a p hp v w :=
    actual_curvature_skew E A hA hC hHerm hChart a p hp v w
  obtain ⟨energyUp, hContinuous, hPoint, hSix, hZero, hMass⟩ :=
    OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap.the_same_native_asd_curvature_supplies_the_six_pair_energy_input_for_the_gap
      E A hA hC upWedge upDensity hUpWedge hUpDensity hASD hSkew
  have hIntegrable :=
    OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap.the_same_continuous_original_energy_is_integrable_on_the_round_sphere
      energyUp hContinuous
  have hTotalZero :=
    OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap.the_same_nonnegative_round_energy_vanishes_pointwise_exactly_at_zero_total
      energyUp hContinuous (fun p => (hPoint p).1)
  refine ⟨hSkew, energyUp, hContinuous, hPoint, hSix, hZero, hMass, hIntegrable,
    hTotalZero.trans ?_⟩
  exact ⟨fun h a p hp v w => (hZero p).mp (h p) a hp v w,
    fun h p => (hZero p).mpr (fun a hp v w => h a p hp v w)⟩
end KnotHolonomy.ProofExecution20261113.OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput
