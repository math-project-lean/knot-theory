import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000






namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
universe u


open KnotHolonomy.Dots.Development.GaugeGeometry

private instance lpFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lip_extension_of_same_l2_slots
    {P A X F F' : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup F] [CompleteSpace F] [NormedAddCommGroup F']
    (approx : X → ℕ → A)
    (coreLow : A → Lp F 2 μ) (coreNext : A → Lp F' 2 μ)
    (low : X → Lp F 2 μ) (next : X → Lp F' 2 μ)
    (hLow : ∀ x, Tendsto (fun n => coreLow (approx x n)) atTop (𝓝 (low x)))
    (hNext : ∀ x, Tendsto (fun n => coreNext (approx x n)) atTop (𝓝 (next x)))
    (w : A → Lp F 4 μ) (C : ℝ) (hC : 0 < C)
    (hCore : ∀ a, (fun q => w a q) =ᵐ[μ] (fun q => coreLow a q))
    (hBound : ∀ a b, ‖w a - w b‖ ≤ C*(‖coreLow a - coreLow b‖+‖coreNext a-coreNext b‖)) :
    ∃ lift : X → Lp F 4 μ,
      (∀ x, (fun q => lift x q) =ᵐ[μ] (fun q => low x q)) ∧
      (∀ x y, ‖lift x-lift y‖ ≤ C*(‖low x-low y‖+‖next x-next y‖)) := by
  have hEx (x : X) : ∃ v : Lp F 4 μ, Tendsto (fun n => w (approx x n)) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hd : 0 < ε/(2*C) := div_pos hε (mul_pos (by norm_num) hC)
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp (hLow x).cauchySeq (ε/(2*C)) hd
    obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp (hNext x).cauchySeq (ε/(2*C)) hd
    refine ⟨max n m, fun j hj k hk => ?_⟩
    have h₁ := hn j ((le_max_left _ _).trans hj) k ((le_max_left _ _).trans hk)
    have h₂ := hm j ((le_max_right _ _).trans hj) k ((le_max_right _ _).trans hk)
    rw [dist_eq_norm] at h₁ h₂ ⊢
    refine (hBound _ _).trans_lt ?_
    rw [lt_div_iff₀ (mul_pos (by norm_num) hC)] at h₁ h₂
    nlinarith
  choose lift hLift using hEx
  refine ⟨lift,?_,?_⟩
  · intro x
    apply tendstoInMeasure_ae_unique (u := atTop) (f := fun n q => w (approx x n) q)
    · exact tendstoInMeasure_of_tendsto_Lp (hLift x)
    · exact (tendstoInMeasure_of_tendsto_Lp (hLow x)).congr_left (fun n => (hCore (approx x n)).symm)
  · intro x y
    have hL := ((hLift x).sub (hLift y)).norm
    have hR := ((((hLow x).sub (hLow y)).norm.add
      ((hNext x).sub (hNext y)).norm).const_mul C)
    exact le_of_tendsto_of_tendsto hL hR
      (Eventually.of_forall (fun n => hBound (approx x n) (approx y n)))

open private originalDeckUnitaryAction_hasLiteralEquivalence from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

section ActualGaugePointOperations

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G)

private theorem gauge_point_inverse_continuous :
    Continuous (ASDWeightedGauge.ContinuousGauge.inverse E) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun u : ASDWeightedGauge.ContinuousGauge E =>
      (ASDWeightedGauge.ContinuousGauge.forward E u,ASDWeightedGauge.ContinuousGauge.backward E u)) :=
    continuous_induced_dom
  exact h.snd.prodMk h.fst

private theorem gauge_point_product_continuous [LocallyCompactSpace (ASDWeightedGauge.OriginalTotal E)] :
    Continuous (fun u : ASDWeightedGauge.ContinuousGauge E × ASDWeightedGauge.ContinuousGauge E =>
      ASDWeightedGauge.ContinuousGauge.compose E u.1 u.2) := by
  let forward := ASDWeightedGauge.ContinuousGauge.forward E
  let backward := ASDWeightedGauge.ContinuousGauge.backward E
  have h : Continuous (fun u : ASDWeightedGauge.ContinuousGauge E => (forward u,backward u)) :=
    continuous_induced_dom
  have hf := (h.fst.comp continuous_fst).compCM (h.fst.comp continuous_snd)
  have hb := (h.snd.comp continuous_snd).compCM (h.snd.comp continuous_fst)
  apply continuous_induced_rng.mpr
  exact hf.prodMk hb

private def smooth_gauge_one : ASDConfiguration.SmoothGauge E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {
    map := (ASDWeightedGauge.ContinuousGauge.identity E).map
    hermitian := (ASDWeightedGauge.ContinuousGauge.identity E).hermitian
    determinant := (ASDWeightedGauge.ContinuousGauge.identity E).determinant
    smooth := contMDiff_id
    inverse_smooth := contMDiff_id }

private def smooth_gauge_inverse (u : ASDConfiguration.SmoothGauge E) : ASDConfiguration.SmoothGauge E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let v := ASDWeightedGauge.ContinuousGauge.inverse E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  exact {
    map := v.map
    hermitian := v.hermitian
    determinant := v.determinant
    smooth := u.inverse_smooth
    inverse_smooth := u.smooth }

private def smooth_gauge_product (u v : ASDConfiguration.SmoothGauge E) : ASDConfiguration.SmoothGauge E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let w := ASDWeightedGauge.ContinuousGauge.compose E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)
  exact {
    map := w.map
    hermitian := w.hermitian
    determinant := w.determinant
    smooth := u.smooth.comp v.smooth
    inverse_smooth := v.inverse_smooth.comp u.inverse_smooth }

private theorem smooth_gauge_product_orbifold {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (u v : ASDConfiguration.SmoothGauge E)
    (hu : ASDWeightedGauge.OrbifoldSmoothGauge E atlas u)
    (hv : ASDWeightedGauge.OrbifoldSmoothGauge E atlas v) :
    ASDWeightedGauge.OrbifoldSmoothGauge E atlas (smooth_gauge_product E u v) := by
  intro s
  let C := atlas.charts s
  obtain ⟨U,hU,hUval,hUG,hUD⟩ := hu s
  obtain ⟨V,hV,hVval,hVG,hVD⟩ := hv s
  refine ⟨fun z => U z * V z, hU.mul hV, ?_, ?_, ?_⟩
  · intro z w
    change U z.val (V z.val w) =
      C.unitaryFrame z (u.map _ (v.map _ ((C.unitaryFrame z).symm w)))
    rw [hVval z w, hUval, LinearIsometryEquiv.symm_apply_apply]
  · intro z hz w₁ w₂
    exact ⟨((hUG z hz (V z w₁) (V z w₂)).1).trans (hVG z hz w₁ w₂).1,
      ((hUG z hz (V z w₁) (V z w₂)).2).trans (hVG z hz w₁ w₂).2⟩
  · intro k z hz w
    change U (ASDAdjoint.deckCoordinates ν k z)
        (V (ASDAdjoint.deckCoordinates ν k z) w) =
      ASDAdjoint.deckUnitaryAction ν C.ell k (U z (V z (ASDAdjoint.deckUnitaryAction ν C.ell (-k) w)))
    obtain ⟨e,he,heInv⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
    have hCancel (x : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell (-k)
        (ASDAdjoint.deckUnitaryAction ν C.ell k x) = x := by
      rw [← he, ← heInv, ContinuousLinearEquiv.symm_apply_apply]
    rw [hVD k z hz w, hUD k z hz, hCancel]

end ActualGaugePointOperations

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

private def cfc_model_read {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ}
    (b : Module.Basis (Fin r) ℝ F) : F →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun A := WithLp.toLp 2 (fun i => ∑ j : Fin r,
    CFC.sqrt (Matrix.gram ℝ b) i j * b.repr A j)
  map_add' A B := by
    apply PiLp.ext
    intro i
    simp only [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]
    rfl
  map_smul' c A := by
    apply PiLp.ext
    intro i
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
    change (∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j * (c*b.repr A j)) =
      c*(∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j * b.repr A j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

private theorem cfc_model_bijective {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) :
    Function.Bijective (cfc_model_read b) := by
  let Q := CFC.sqrt (Matrix.gram ℝ b)
  have hG : (Matrix.gram ℝ b).PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hu : IsUnit Q := (CFC.isUnit_sqrt_iff _ hG.posSemidef.nonneg).2 hG.isUnit
  constructor
  · intro A B h
    apply b.equivFun.injective
    apply (Matrix.mulVec_injective_iff_isUnit).2 hu
    exact congrArg WithLp.ofLp h
  · intro v
    obtain ⟨c,hc⟩ := (Matrix.mulVec_surjective_iff_isUnit).2 hu (WithLp.ofLp v)
    refine ⟨b.equivFun.symm c,?_⟩
    apply PiLp.ext
    intro i
    change (Q *ᵥ b.equivFun (b.equivFun.symm c)) i = v i
    rw [b.equivFun.apply_symm_apply,hc]

private def cfc_model_equiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (b : Module.Basis (Fin r) ℝ F) :
    F ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (LinearEquiv.ofBijective (cfc_model_read b) (cfc_model_bijective b)).toContinuousLinearEquiv

open private originalEndMultiplication originalEndFrame_productValue
  originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  pack pack_zero rank_normal splits splitNil leftDirections rightDirections parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private abbrev CFCWord (n : ℕ) := Fin n → Fin 4
private abbrev CFCBlock (r n : ℕ) := EuclideanSpace ℝ (CFCWord n × Fin r)
private abbrev CFCFiber (r : ℕ) := EuclideanSpace ℝ (Fin r)

private def endModelProduct (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) :
    CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r :=
  let C := cfc_model_equiv b
  let P := originalEndMultiplication SU2Model
  let M := P.bilinearComp C.symm.toContinuousLinearMap C.symm.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (CFCFiber r) (ASDWeightedGauge.EndModel)
    (CFCFiber r)) C.toContinuousLinearMap).comp M

private theorem endModelProduct_apply (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
    (a c : ASDWeightedGauge.EndModel) :
    endModelProduct r b (cfc_model_equiv b a) (cfc_model_equiv b c) =
      cfc_model_equiv b (originalEndMultiplication SU2Model a c) := by
  change cfc_model_equiv b (originalEndMultiplication SU2Model
    ((cfc_model_equiv b).symm (cfc_model_equiv b a))
    ((cfc_model_equiv b).symm (cfc_model_equiv b c))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

private def end_block_slot (r p : ℕ) (i : CFCWord p) : CFCBlock r p →L[ℝ] CFCFiber r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun j => x (i,j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private def end_block_right (r p m t : ℕ)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (a : CFCWord t → CFCWord p) (c : CFCWord t → CFCWord m) (x : CFCBlock r p) :
    CFCBlock r m →L[ℝ] CFCBlock r t :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => WithLp.toLp 2 fun i =>
      B (end_block_slot r p (a i.1) x) (end_block_slot r m (c i.1) y) i.2
    map_add' := by
      intro y z
      apply PiLp.ext
      intro i
      let X := end_block_slot r p (a i.1) x
      let Y := end_block_slot r m (c i.1)
      change B X (Y (y+z)) i.2 = B X (Y y) i.2 + B X (Y z) i.2
      simp only [map_add,PiLp.add_apply]
    map_smul' := by
      intro d y
      apply PiLp.ext
      intro i
      let X := end_block_slot r p (a i.1) x
      let Y := end_block_slot r m (c i.1)
      change B X (Y (d • y)) i.2 = d • B X (Y y) i.2
      simp only [map_smul,PiLp.smul_apply] }

private def end_block_product (r p m t : ℕ)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (a : CFCWord t → CFCWord p) (c : CFCWord t → CFCWord m) :
    CFCBlock r p →L[ℝ] CFCBlock r m →L[ℝ] CFCBlock r t :=
  LinearMap.toContinuousLinearMap {
    toFun := end_block_right r p m t B a c
    map_add' := by
      intro x z
      apply ContinuousLinearMap.ext
      intro y
      apply PiLp.ext
      intro i
      let X := end_block_slot r p (a i.1)
      let Y := end_block_slot r m (c i.1) y
      change B (X (x+z)) Y i.2 = B (X x) Y i.2 + B (X z) Y i.2
      simp only [map_add,add_apply,PiLp.add_apply]
    map_smul' := by
      intro d x
      apply ContinuousLinearMap.ext
      intro y
      apply PiLp.ext
      intro i
      let X := end_block_slot r p (a i.1)
      let Y := end_block_slot r m (c i.1) y
      change B (X (d • x)) Y i.2 = d • B (X x) Y i.2
      simp only [map_smul,smul_apply,PiLp.smul_apply] }

private theorem end_block_product_apply (r p m t : ℕ)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (a : CFCWord t → CFCWord p) (c : CFCWord t → CFCWord m)
    (x : CFCBlock r p) (y : CFCBlock r m) (i : CFCWord t) (l : Fin r) :
    end_block_product r p m t B a c x y (i,l) =
      B (end_block_slot r p (a i) x) (end_block_slot r m (c i) y) l := rfl

set_option linter.style.haveILetI false in
private theorem original_identity_core :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  ∃ u : S.Gauge,
    (ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd S.order) u =
      ASDWeightedGauge.ContinuousGauge.identity E := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let m := S.order
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let D := S.nativeEnd
  let u := smooth_gauge_one E
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  have hOrb : ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas u := by
    intro s
    let C := S.atlas.charts s
    refine ⟨fun _ => ContinuousLinearMap.id ℂ SU2Model,contDiffOn_const,?_,?_,?_⟩
    · intro z v
      exact (LinearIsometryEquiv.apply_symm_apply (C.unitaryFrame z) v).symm
    · intro z hz v w
      exact ⟨rfl,rfl⟩
    · intro k z hz v
      obtain ⟨e,he,hInv⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
      change v = ASDAdjoint.deckUnitaryAction ν C.ell k
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v)
      rw [← he,← hInv,ContinuousLinearEquiv.apply_symm_apply]
  let I0 : ASDWeightedGauge.EndSection E := fun q => ContinuousLinearMap.id ℂ (E.Fiber q)
  have hI : ASDWeightedGauge.SmoothEndSection E H I0 := by
    intro q
    apply (contMDiffAt_section q).mpr
    let e := trivializationAt F V q
    have he : (fun x => (e ⟨x,I0 x⟩).2) =ᶠ[𝓝 q]
        fun _ : P => (show F from ContinuousLinearMap.id ℂ SU2Model) := by
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with x hx
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
      have hL := e.coe_continuousLinearEquivAt_eq' (R := ℝ) hx
      rw [← hL]
      change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (e.continuousLinearEquivAt ℝ x hx (I0 x)) =
        ContinuousLinearMap.id ℂ SU2Model
      rw [H.frame_conjugation q x hx]
      apply ContinuousLinearMap.ext
      intro v
      exact (H.unitaryFrame q x hx).apply_symm_apply v
    exact contMDiffAt_const.congr_of_eventuallyEq he
  have hSmooth : CovariantSobolev.SmoothTensor F T := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H T).mpr
    intro U hU X hX
    change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q, I0 q⟩ : TotalSpace F V)) U
    exact hI.contMDiffOn
  have hD (q : P) (v : TangentSpace (𝓡 4) q) : D.val I0 q v = 0 := by
    change ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (D.val I0 q v) = 0
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
    rw [← hsw,D.property.2 I0 s hI hs q v]
    change Aref s q v - Aref s q v = 0
    exact sub_self _
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  have hHigher (j : ℕ) :
      ∀ (X : Fin (CovariantSobolev.tensorRank 0 (j+1)) → Field) (q : P),
        CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) X q = 0 := by
    induction j with
    | zero =>
      intro X q
      change D.val I0 q (X (0 : Fin 1) q) - (∑ i : Fin 0, _) = 0
      simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
      exact hD q (X (0 : Fin 1) q)
    | succ j ih =>
      intro X q
      let tail := Fin.tail X
      let Y (i : Fin (CovariantSobolev.tensorRank 0 (j+1))) :=
        Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (X (0 : Fin (CovariantSobolev.tensorRank 0 (j+1)+1))))
      change D.val (fun p => CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) tail p)
          q (X (0 : Fin (CovariantSobolev.tensorRank 0 (j+1)+1)) q) - (∑ i, CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) (Y i) q) = 0
      have h0 : (fun p => CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) tail p) = 0 :=
        funext fun p => ih tail p
      rw [h0,CovariantDerivative.zero]
      simp [ih]
  have hRead (j : Fin m) : CovariantSobolev.weightedJet F g D.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T (j.val+1) = 0 := by
    funext q
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient F ASDWeightedGauge.endCoefficientBasis q
      (CovariantSobolev.jetAt F g D.val T (j.val+1) q
        (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 = 0
    unfold CovariantSobolev.jetAt
    rw [hHigher]
    simp [CovariantSobolev.metricFiberCoefficient]
  let idCore : ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref D m :=
    ⟨u,hOrb,hSmooth,fun j => by
      rw [hRead j]
      exact MemLp.zero⟩
  refine ⟨⟨ASDWeightedGauge.coreGraphMap E H S.atlas g μ Aref D m idCore,
    subset_closure (mem_range_self idCore)⟩,rfl⟩

section BoundedGaugeFactor

variable {P X Y Z : Type*} [MeasurableSpace P] (μ : Measure P)
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (B : X →L[ℝ] Y →L[ℝ] Z)

private theorem bounded_factor_mem (u : P → X) (hu : AEStronglyMeasurable u μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ q ∂μ, ‖u q‖ ≤ C) (v : Lp Y 2 μ) :
    MemLp (fun q => B (u q) (v q)) 2 μ := by
  refine (Lp.memLp v).of_le_mul (c := ‖B‖*C) (B.continuous₂.comp_aestronglyMeasurable₂ hu
    (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [h] with q hq
  calc
    _ ≤ ‖B‖ * ‖u q‖ * ‖v q‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖*C)*‖v q‖ := by gcongr

private theorem bounded_factor_toLp_bound (u : P → X) (hu : AEStronglyMeasurable u μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ q ∂μ, ‖u q‖ ≤ C) (v : Lp Y 2 μ) :
    ‖(bounded_factor_mem μ B u hu C hC h v).toLp (fun q => B (u q) (v q))‖ ≤ ‖B‖*C*‖v‖ := by
  let L (v : Lp Y 2 μ) := bounded_factor_mem μ B u hu C hC h v
  have hnon : 0 ≤ ‖B‖*C := mul_nonneg (norm_nonneg B) hC
  have hn : eLpNorm (fun q => B (u q) (v q)) 2 μ ≤
      ENNReal.ofReal (‖B‖*C) * eLpNorm v 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖B‖*C)
      ((L v).aestronglyMeasurable) (by
        filter_upwards [h] with q hq
        exact (B.le_opNorm₂ _ _).trans (by gcongr)) 2
  rw [Lp.norm_toLp]
  calc
    _ ≤ (ENNReal.ofReal (‖B‖*C) * eLpNorm v 2 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp v).eLpNorm_ne_top) hn
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hnon,← Lp.norm_def]

private def bounded_factor_l2 (u : P → X) (hu : AEStronglyMeasurable u μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ q ∂μ, ‖u q‖ ≤ C) :
    Lp Y 2 μ →L[ℝ] Lp Z 2 μ := by
  let L (v : Lp Y 2 μ) := bounded_factor_mem μ B u hu C hC h v
  let value (v : Lp Y 2 μ) : Lp Z 2 μ := (L v).toLp (fun q => B (u q) (v q))
  let M : Lp Y 2 μ →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := value
      map_add' := by
        intro v w
        apply Lp.ext
        change ∀ᵐ q ∂μ, value (v+w) q = (value v+value w) q
        filter_upwards [(L (v+w)).coeFn_toLp,(L v).coeFn_toLp,(L w).coeFn_toLp,
          Lp.coeFn_add v w,Lp.coeFn_add (value v) (value w)]
          with q hsum hv hw h₂ h₃
        change value (v+w) q = _ at hsum
        change value v q = _ at hv
        change value w q = _ at hw
        rw [hsum,h₃]
        simp only [Pi.add_apply] at h₂ ⊢
        rw [hv,hw,h₂,map_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        change ∀ᵐ q ∂μ, value (c • v) q = (c • value v) q
        filter_upwards [(L (c • v)).coeFn_toLp,(L v).coeFn_toLp,
          Lp.coeFn_smul c v,Lp.coeFn_smul c (value v)]
          with q hc hv h₂ h₃
        change value (c • v) q = _ at hc
        change value v q = _ at hv
        rw [hc,h₃]
        simp only [Pi.smul_apply] at h₂ ⊢
        rw [hv,h₂,map_smul] }
  exact M.mkContinuous (‖B‖*C) (bounded_factor_toLp_bound μ B u hu C hC h)

private theorem bounded_factor_read (u : P → X) (hu : AEStronglyMeasurable u μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ q ∂μ, ‖u q‖ ≤ C) (v : Lp Y 2 μ) :
    (fun q => bounded_factor_l2 μ B u hu C hC h v q) =ᵐ[μ] fun q => B (u q) (v q) :=
  (bounded_factor_mem μ B u hu C hC h v).coeFn_toLp

private theorem bounded_factor_bound (u : P → X) (hu : AEStronglyMeasurable u μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ q ∂μ, ‖u q‖ ≤ C) :
    ‖bounded_factor_l2 μ B u hu C hC h‖ ≤ ‖B‖ * C := by
  apply (bounded_factor_l2 μ B u hu C hC h).opNorm_le_bound (mul_nonneg (norm_nonneg B) hC)
  exact bounded_factor_toLp_bound μ B u hu C hC h

private theorem bounded_factor_tendsto (u : ℕ → P → X) (U : P → X)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hU : AEStronglyMeasurable U μ)
    (C : ℝ) (hC : 0 ≤ C) (huB : ∀ n, ∀ᵐ q ∂μ, ‖u n q‖ ≤ C)
    (hUB : ∀ᵐ q ∂μ, ‖U q‖ ≤ C)
    (huT : ∀ᵐ q ∂μ, Tendsto (fun n => u n q) atTop (𝓝 (U q)))
    (v : ℕ → Lp Y 2 μ) (V : Lp Y 2 μ) (hvT : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => bounded_factor_l2 μ B (u n) (hu n) C hC (huB n) (v n))
      atTop (𝓝 (bounded_factor_l2 μ B U hU C hC hUB V)) := by
  let M n := bounded_factor_l2 μ B (u n) (hu n) C hC (huB n)
  let N := bounded_factor_l2 μ B U hU C hC hUB
  have hFixed : Tendsto (fun n => M n V) atTop (𝓝 (N V)) := by
    let f n q := B (u n q) (V q)
    let g q := B (U q) (V q)
    let hf n := bounded_factor_mem μ B (u n) (hu n) C hC (huB n) V
    let hg := bounded_factor_mem μ B U hU C hC hUB V
    change Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr
    let b q := 2*‖B‖*C*‖V q‖
    have hb : MemLp b 2 μ := (Lp.memLp V).norm.const_mul _
    have hSub (n : ℕ) : AEStronglyMeasurable (f n - g) μ :=
      (hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable
    have hbnd (n : ℕ) : ∀ᵐ q ∂μ, ‖(f n - g) q‖ ≤ ‖b q‖ := by
      filter_upwards [huB n,hUB] with q h₁ h₂
      change ‖f n q - g q‖ ≤ ‖b q‖
      have hfn : ‖f n q‖ ≤ ‖B‖*C*‖V q‖ :=
        (B.le_opNorm₂ _ _).trans (by gcongr)
      have hgq : ‖g q‖ ≤ ‖B‖*C*‖V q‖ :=
        (B.le_opNorm₂ _ _).trans (by gcongr)
      exact (norm_sub_le _ _).trans (by
        dsimp [b]
        rw [abs_of_nonneg (by positivity)]
        linarith)
    have hPow : Tendsto (fun n => ∫⁻ q, ‖(f n - g) q‖ₑ ^ (2 : ℝ) ∂μ)
        atTop (𝓝 0) := by
      let bound := fun q => ‖b q‖ₑ ^ (2 : ℝ)
      have hfin : (∫⁻ q, bound q ∂μ) ≠ ⊤ := by
        have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞))
          (by norm_num) (by norm_num) hb.aestronglyMeasurable
        change eLpNorm b 2 μ = (∫⁻ q, bound q ∂μ) ^ (1/2 : ℝ) at heq
        intro htop
        rw [htop,ENNReal.top_rpow_of_pos (by norm_num)] at heq
        exact hb.eLpNorm_ne_top heq
      have hzero : (∫⁻ _q : P, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
      rw [← hzero]
      apply tendsto_lintegral_of_dominated_convergence' bound
      · intro n
        exact (ENNReal.continuous_rpow_const.comp_aestronglyMeasurable
          (hSub n).enorm.aestronglyMeasurable).aemeasurable
      · intro n
        filter_upwards [hbnd n] with q hq
        exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hq) (by norm_num)
      · exact hfin
      · filter_upwards [huT] with q hq
        have ht := (((B.flip (V q)).continuous.tendsto (U q)).comp hq).sub
          (tendsto_const_nhds (x := B (U q) (V q)))
        have hte : Tendsto (fun n => f n q - g q) atTop (𝓝 0) := by
          simpa only [ContinuousLinearMap.flip_apply,sub_self,Function.comp_apply,f,g] using ht
        have hte' : Tendsto (fun n => ‖f n q - g q‖ₑ) atTop (𝓝 0) := by simpa using hte.enorm
        have hr := (ENNReal.continuous_rpow_const (y := (2:ℝ)).tendsto 0).comp hte'
        simpa only [Pi.sub_apply,Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)] using hr
    have hp := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ)).tendsto 0).comp hPow
    have hRead (n : ℕ) : eLpNorm (f n - g) 2 μ =
        (∫⁻ q, ‖(f n - g) q‖ₑ ^ (2 : ℝ) ∂μ) ^ (1/2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) (hSub n)
    simp_rw [hRead]
    simpa [Function.comp_def] using hp
  have hSmall : Tendsto (fun n => M n (v n - V)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hR := ((hvT.sub (tendsto_const_nhds (x := V))).norm).const_mul (‖B‖*C)
    simp only [sub_self,norm_zero,mul_zero] at hR
    apply squeeze_zero (fun _ => norm_nonneg _) _ hR
    intro n
    exact ((M n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bounded_factor_bound μ B _ _ _ _ _) (norm_nonneg _))
  have hSum := hSmall.add hFixed
  simpa only [map_sub,sub_add_cancel,zero_add] using hSum

end BoundedGaugeFactor

set_option linter.style.haveILetI false in
private theorem preferred_end_coefficient_product :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let b := ASDWeightedGauge.endCoefficientBasis;
    ∀ (q : P) (x y : V q),
      CFCMetricReadout.originalFiberIsometry F (V := V) q b
        (originalEndMultiplication (E.Fiber q) x y) =
      endModelProduct ASDWeightedGauge.endCoefficientDimension b
        (CFCMetricReadout.originalFiberIsometry F (V := V) q b x)
        (CFCMetricReadout.originalFiberIsometry F (V := V) q b y) := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V b q x y
  let C := cfc_model_equiv b
  let coord := CovariantSobolev.fiberCoordinates F (V := V) q
  have hGram : CovariantSobolev.fiberGram F (V := V) b q = Matrix.gram ℝ b := by
    ext i j
    change inner ℝ (coord.symm (b i)) (coord.symm (b j)) = inner ℝ (b i) (b j)
    have h := EndTensorBorelReadout.trivialization_inner E H q q
      (mem_baseSet_trivializationAt F V q) (coord.symm (b i)) (coord.symm (b j))
    change inner ℝ (coord (coord.symm (b i))) (coord (coord.symm (b j))) = _ at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm
  have hRead (z : V q) : CFCMetricReadout.originalFiberIsometry F (V := V) q b z = C (coord z) := by
    apply PiLp.ext
    intro i
    change (∑ j, CFC.sqrt (CovariantSobolev.fiberGram F (V := V) b q) i j *
      b.repr (coord z) j) = _
    rw [hGram]
    rfl
  have hProd : coord (originalEndMultiplication (E.Fiber q) x y) =
      originalEndMultiplication SU2Model (coord x) (coord y) := by
    change ASDAdjoint.FrobeniusEnd.toEnd SU2Model
        (coord (originalEndMultiplication (E.Fiber q) x y)) =
      (ASDAdjoint.FrobeniusEnd.toEnd _ (coord x)).comp (ASDAdjoint.FrobeniusEnd.toEnd _ (coord y))
    exact originalEndFrame_productValue S q q (mem_baseSet_trivializationAt F V q) x y
  rw [hRead,hRead,hRead,endModelProduct_apply,hProd]

private abbrev endRank := CovariantSobolev.tensorRank 0
private def end_derivative_word {X : Type*} {n : ℕ} (v : Fin (endRank n) → X) :
    Fin n → X := fun i => v (Fin.cast (rank_normal 0 n).symm i)

private theorem end_pack_word {X : Type*} {n : ℕ} (v : Fin (endRank n) → X) :
    pack 0 n (end_derivative_word v) Fin.elim0 = v := by
  funext l
  let i : Fin n := Fin.cast (rank_normal 0 n) l
  change Fin.append (end_derivative_word v) Fin.elim0 i = v l
  have hi : i.castAdd 0 = i := Fin.ext rfl
  rw [← hi,Fin.append_left]
  rfl

private theorem end_pack_map {X Y : Type*} (f : X → Y) {n : ℕ} (d : Fin n → X) :
    pack 0 n (f ∘ d) Fin.elim0 = f ∘ pack 0 n d Fin.elim0 := by
  funext i
  change Fin.append (f ∘ d) Fin.elim0 (Fin.cast (rank_normal 0 n) i) =
    f (Fin.append d Fin.elim0 (Fin.cast (rank_normal 0 n) i))
  let k : Fin n := Fin.cast (rank_normal 0 n) i
  have hk : k.castAdd 0 = k := Fin.ext rfl
  change Fin.append (f ∘ d) Fin.elim0 k = f (Fin.append d Fin.elim0 k)
  rw [← hk,Fin.append_left,Fin.append_left]
  rfl

private def end_left_word {n : ℕ} (s : OrderedSplit n) (v : CFCWord (endRank n)) :
    CFCWord (endRank (OrderedSplit.left s)) :=
  pack 0 _ (leftDirections s (end_derivative_word v)) Fin.elim0

private def end_right_word {n : ℕ} (s : OrderedSplit n) (v : CFCWord (endRank n)) :
    CFCWord (endRank (OrderedSplit.right s)) :=
  pack 0 _ (rightDirections s (end_derivative_word v)) Fin.elim0

private theorem end_orders_add {n : ℕ} (s : OrderedSplit n) :
    OrderedSplit.left s + OrderedSplit.right s = n := by
  simpa using Fintype.card_congr (OrderedSplit.order s)

private def end_read_product {n : ℕ} (r : ℕ)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r) (s : OrderedSplit n) :
    CFCBlock r (endRank (OrderedSplit.left s)) →L[ℝ]
      CFCBlock r (endRank (OrderedSplit.right s)) →L[ℝ] CFCBlock r (endRank n) :=
  end_block_product r _ _ _ B (end_left_word s) (end_right_word s)

set_option linter.style.haveILetI false in
private theorem smooth_gauge_product_has_actual_ordered_slots :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  ∀ (u v : ASDConfiguration.SmoothGauge E),
    let T := fun a => ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E a);
    let R := fun a j => CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) (T a) j;
    CovariantSobolev.SmoothTensor F (T u) → CovariantSobolev.SmoothTensor F (T v) →
    CovariantSobolev.SmoothTensor F (T (smooth_gauge_product E u v)) ∧
      ∀ (j : ℕ) (q : P), R (smooth_gauge_product E u v) j q =
        ((splits j).map fun s =>
          end_read_product r (endModelProduct r b) s
            (R u (OrderedSplit.left s) q) (R v (OrderedSplit.right s) q)).sum := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V b r u v _T _R hu hv
  let D := S.nativeEnd
  let a := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  let c := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)
  let w := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E
    (smooth_gauge_product E u v))
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := V) q b
  let B := endModelProduct r b
  let Tan := TangentSpace (𝓡 4) (M := P)
  let T0 := CovariantSobolev.Tensor (n := 4) (V := V) 0
  let atJet (T : T0) (j : ℕ) (q : P) := CovariantSobolev.jetAt F g D.val T j q
  let R (T : T0) (j : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) T j
  let Z (q : P) := CovariantSobolev.metricFrame g q
  let M (q : P) := originalEndMultiplication (E.Fiber q)
  obtain ⟨x,hx,hFormula⟩ := originalNativeEndTensorProduct_allOrderedJets S 0 0 a c hu hv
  have hOrder (q : P) (j : ℕ) (d : Fin j → Tan q) :
      atJet x j q (pack 0 j d Fin.elim0) =
      ((splits j).map fun s =>
        M q (atJet a (OrderedSplit.left s) q (pack 0 _ (leftDirections s d) Fin.elim0))
          (atJet c (OrderedSplit.right s) q (pack 0 _ (rightDirections s d) Fin.elim0))).sum := by
    have h := hFormula q j d Fin.elim0 Fin.elim0
    have empty : Fin.append (Fin.elim0 : Fin 0 → Tan q) Fin.elim0 = Fin.elim0 :=
      funext fun i => Fin.elim0 (show Fin 0 from i)
    rw [empty,← list_splits j d,List.map_map] at h
    refine h.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro s _
    exact congrArg₂ (fun (a b : V q) => M q a b)
      (list_get_eval (atJet a · q) (leftDirections s d) Fin.elim0)
      (list_get_eval (atJet c · q) (rightDirections s d) Fin.elim0)
  have hxw : x = w := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro args
    have hz := hOrder q 0 Fin.elim0
    change atJet x 0 q (pack 0 0 Fin.elim0 Fin.elim0) =
      M q (atJet a 0 q (pack 0 0 (leftDirections splitNil Fin.elim0) Fin.elim0))
        (atJet c 0 q (pack 0 0 (rightDirections splitNil Fin.elim0) Fin.elim0)) + 0 at hz
    simp only [pack_zero,add_zero] at hz
    change x q (fun l => FiberBundle.extend (Model 4) (Fin.elim0 l) q) =
      M q (a q (fun l => FiberBundle.extend (Model 4) (Fin.elim0 l) q))
        (c q (fun l => FiberBundle.extend (Model 4) (Fin.elim0 l) q)) at hz
    simp only [FiberBundle.extend_apply_self] at hz
    rw [show args = Fin.elim0 from funext fun i => Fin.elim0 (show Fin 0 from i)]
    exact hz
  have hw : CovariantSobolev.SmoothTensor F w := hxw ▸ hx
  refine ⟨hw,?_⟩
  intro j q
  apply PiLp.ext
  intro i
  let v₀ : CFCWord (endRank j) := i.1
  let d := end_derivative_word v₀
  have hArg : pack 0 j (Z q ∘ d) Fin.elim0 = Z q ∘ v₀ :=
    (end_pack_map (Z q) d).trans (congrArg _ (end_pack_word v₀))
  have hEqs := hOrder q j (Z q ∘ d)
  rw [hArg,hxw] at hEqs
  have hSlot (T : T0) (n : ℕ) (ζ : CFCWord (endRank n)) :
      end_block_slot r (endRank n) ζ (R T n q) = CF q (atJet T n q (Z q ∘ ζ)) := by
    apply PiLp.ext
    intro l
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  have hCFC := preferred_end_coefficient_product S q
  let coord : V q →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i.2).comp (CF q).toContinuousLinearMap
  change (R w j q) i = _
  have hAt : (R w j q) i = coord (atJet w j q (Z q ∘ v₀)) := by
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  rw [hAt]
  rw [hEqs,map_list_sum,List.map_map]
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : (CFCWord (endRank j) × Fin r) => ℝ) i
  change _ = proj (((splits j).map (fun s => end_read_product r B s
    (R a (OrderedSplit.left s) q) (R c (OrderedSplit.right s) q))).sum)
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply,end_read_product]
  have hLeft : pack 0 (OrderedSplit.left s) (leftDirections s (Z q ∘ d)) Fin.elim0 =
      Z q ∘ end_left_word s v₀ := end_pack_map (Z q) (leftDirections s d)
  have hRight : pack 0 (OrderedSplit.right s) (rightDirections s (Z q ∘ d)) Fin.elim0 =
      Z q ∘ end_right_word s v₀ := end_pack_map (Z q) (rightDirections s d)
  rw [hLeft,hRight]
  let x := atJet a (OrderedSplit.left s) q (Z q ∘ end_left_word s v₀)
  let y := atJet c (OrderedSplit.right s) q (Z q ∘ end_right_word s v₀)
  change (CF q (M q x y)).ofLp i.2 =
    ((end_block_product r _ _ _ B (end_left_word s) (end_right_word s)
      (R a (OrderedSplit.left s) q) (R c (OrderedSplit.right s) q)).ofLp i)
  rw [end_block_product_apply,hSlot,hSlot]
  exact congrArg (fun b : CFCFiber r => b i.2) (hCFC x y)

private def norm_regularization (ε a : ℝ) : ℝ :=
  Real.sqrt (ε^2+a^2) - ε

private theorem norm_regularization_nonneg_le {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) :
    0 ≤ norm_regularization ε a ∧ norm_regularization ε a ≤ a := by
  have h₀ : 0 ≤ ε^2+a^2 := by positivity
  have h₁ := Real.sqrt_nonneg (ε^2+a^2)
  have h₂ := Real.sq_sqrt h₀
  constructor
  · unfold norm_regularization
    nlinarith [sq_nonneg a]
  · unfold norm_regularization
    nlinarith [mul_nonneg hε ha]

private theorem norm_regularization_tendsto (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => norm_regularization (1/((n : ℝ)+1)) a) atTop (𝓝 a) := by
  have hε : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Continuous (fun ε : ℝ => norm_regularization ε a) :=
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).sub continuous_id
  have h := (hc.tendsto 0).comp hε
  rw [show norm_regularization 0 a = a by
    simp [norm_regularization, Real.sqrt_sq_eq_abs,abs_of_nonneg ha]] at h
  exact h

private theorem scalar_regularizations_keep_uniform_four_bound {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (a : P → ℝ) (ha : ∀ q, 0 ≤ a q) (hm : AEStronglyMeasurable a μ)
    (B : ℝ≥0∞)
    (hB : ∀ n : ℕ, eLpNorm (fun q => norm_regularization (1/((n : ℝ)+1)) (a q)) 4 μ ≤ B) :
    eLpNorm a 4 μ ≤ B := by
  let f (n : ℕ) q := norm_regularization (1/((n : ℝ)+1)) (a q)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    have hg : Continuous (norm_regularization (1/((n : ℝ)+1))) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).sub continuous_const
    exact hg.comp_aestronglyMeasurable hm
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => f n q) atTop (𝓝 (a q)) :=
    Eventually.of_forall (fun q => norm_regularization_tendsto (a q) (ha q))
  calc
    _ ≤ atTop.liminf (fun n => eLpNorm (f n) 4 μ) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm hf a hm hLim
    _ ≤ atTop.liminf (fun _ : ℕ => B) :=
      liminf_le_liminf (Eventually.of_forall hB)
    _ = B := tendsto_const_nhds.liminf_eq

private theorem scalar_regularization_smooth_and_derivative
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (Q : P → ℝ) (hQ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Q)
    (a : P → ℝ) (ha : ∀ q, 0 ≤ a q) (hValue : ∀ q, Q q = (a q)^2)
    (ε : ℝ) (hε : 0 < ε) :
    (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => norm_regularization ε (a q))) ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q) (B : ℝ), 0 ≤ B →
      ‖mvfderiv (𝓡 4) Q q v‖ ≤ 2*a q*B →
      ‖mvfderiv (𝓡 4) (fun p => norm_regularization ε (a p)) q v‖ ≤ B := by
  let g : ℝ → ℝ := fun r => Real.sqrt (ε^2+r)-ε
  have heq : (fun q => norm_regularization ε (a q)) = g ∘ Q := by
    funext q
    simp only [norm_regularization,g,Function.comp_apply,hValue]
  have hPos (q : P) : 0 < ε^2+Q q := by rw [hValue]; positivity
  rw [heq]
  refine ⟨?_,?_⟩
  · change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => Real.sqrt (ε^2+Q q)-ε)
    intro q
    have hp : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt x) (ε^2+Q q) :=
      Real.contDiffAt_sqrt (hPos q).ne'
    exact (hp.contMDiffAt.comp q ((contMDiff_const.add hQ).contMDiffAt (x := q))).sub
      contMDiffAt_const
  · intro q v B hB hd
    have hg : HasDerivAt g (1/(2*Real.sqrt (ε^2+Q q))) (Q q) := by
      unfold g
      have h := ((Real.hasDerivAt_sqrt (hPos q).ne').comp (Q q)
        ((hasDerivAt_const (Q q) (ε^2)).add (hasDerivAt_id (Q q)))).sub_const ε
      simpa using h
    have hM := mvfderiv_comp_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 4) (f := Q) (g := g) q
      hg.differentiableAt.mdifferentiableAt (hQ.contMDiffAt.mdifferentiableAt (by simp)) v
    rw [hM, mvfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    change ‖mvfderiv (𝓡 4) Q q v * (1/(2*Real.sqrt (ε^2+Q q)))‖ ≤ B
    rw [mul_comm]
    have hroot : 0 < Real.sqrt (ε^2+Q q) := Real.sqrt_pos.2 (hPos q)
    have hbnd : a q ≤ Real.sqrt (ε^2+Q q) := by
      calc
        a q = Real.sqrt ((a q)^2) := (Real.sqrt_sq (ha q)).symm
        _ ≤ Real.sqrt (ε^2+Q q) := Real.sqrt_le_sqrt (by rw [hValue]; nlinarith [sq_nonneg ε])
    rw [norm_mul,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1/(2*Real.sqrt (ε^2+Q q))) * (2*a q*B) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (1/(2*Real.sqrt (ε^2+Q q))) * (2*Real.sqrt (ε^2+Q q)*B) := by gcongr
      _ = B := by field_simp

private theorem model_real_compact_cutoff_from_l2 :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Q : Set (Model 4)), IsCompact Q →
    ∀ (f : Model 4 → ℝ), ContDiffOn ℝ ∞ f originalModelFourOffAxis →
      tsupport f ⊆ Q →
      MemLp f 2 ((volume : Measure (Model 4)).restrict Q) →
    ∀ (M : ℝ≥0∞), M ≠ ⊤ →
      (∀ i : Fin 4, eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
        2 (volume.restrict Q) ≤ M) →
      eLpNorm f 4 volume ≤ C*M := by
  obtain ⟨C,hC,hSob⟩ := original_compact_actual_off_axis_real_H1_L4_bound
  refine ⟨C*4,ENNReal.mul_ne_top hC (by norm_num),?_⟩
  intro Q hQ f hf hs hF M hM hD
  let d (i : Fin 4) z := fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hds (i : Fin 4) : Function.support (d i) ⊆ Q := by
    intro z hz
    apply hs
    apply support_fderiv_subset ℝ
    intro heq
    exact hz (by simp [d,heq])
  have hDiff (i : Fin 4) : ContDiffOn ℝ ∞ (d i) originalModelFourOffAxis :=
    (hf.fderiv_of_isOpen original_model_four_off_axis_isOpen (by simp)).clm_apply contDiffOn_const
  have hAE (i : Fin 4) : AEStronglyMeasurable (d i) volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => ℝ) (hDiff i).continuousOn
  have hLp (i : Fin 4) : MemLp (d i) 2 (volume.restrict Q) :=
    (hD i).trans_lt (lt_top_iff_ne_top.mpr hM)
  have hFid : Q.indicator f = f := Set.indicator_eq_self.mpr (subset_closure.trans hs)
  have hDid (i : Fin 4) : Q.indicator (d i) = d i := Set.indicator_eq_self.mpr (hds i)
  have hF' : MemLp f 2 volume := by
    rw [← hFid]
    exact (memLp_indicator_iff_restrict hQ.measurableSet).mpr hF
  have hD' (i : Fin 4) : MemLp (d i) 2 volume := by
    rw [← hDid i]
    exact (memLp_indicator_iff_restrict hQ.measurableSet).mpr (hLp i)
  have hDnorm (i : Fin 4) : eLpNorm (d i) 2 volume ≤ M := by
    rw [← hDid i, eLpNorm_indicator_eq_eLpNorm_restrict hQ.measurableSet]
    exact hD i
  calc
    _ ≤ C*∑ i : Fin 4, eLpNorm (d i) 2 volume :=
      hSob Q hQ f d hf (subset_closure.trans hs) hds hF' hD' (fun _ _ _ => rfl)
    _ ≤ C*∑ _ : Fin 4, M := by gcongr with i; exact hDnorm i
    _ = _ := by simp [mul_assoc]

private theorem compact_finite_continuous_uniform_bound
    {X I : Type*} [TopologicalSpace X] [Fintype I] (Q : Set X) (hQ : IsCompact Q)
    (f : I → X → ℝ) (hf : ∀ i, ContinuousOn (f i) Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, x ∈ Q → ‖f i x‖ ≤ C := by
  classical
  have hB (i : I) := hQ.bddAbove_image ((hf i).norm)
  choose b hb using hB
  let C := 1+∑ i, max (b i) 0
  have hnon (i : I) : 0 ≤ max (b i) 0 := le_max_right _ _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro i x hx
  exact (hb i ⟨x,hx,rfl⟩).trans
    ((le_max_left _ _).trans ((Finset.single_le_sum (fun j _ => hnon j)
      (Finset.mem_univ i)).trans (by dsimp [C]; linarith)))

private def ScalarRegionalEstimate
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A B : Set (ASDGeometry.Complement G)) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  exact ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f h : ASDGeometry.Complement G → ℝ),
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ f A →
    MemLp f 2 (μ.restrict A) → MemLp h 2 (μ.restrict A) →
    (∀ q ∈ A, ∀ v : TangentSpace (𝓡 4) q,
      ‖mvfderiv (𝓡 4) f q v‖ ≤ h q * Real.sqrt (g.tensor q v v)) →
    eLpNorm f 4 (μ.restrict B) ≤ C*(eLpNorm f 2 (μ.restrict A)+eLpNorm h 2 (μ.restrict A))

set_option linter.style.haveILetI false in
private theorem same_original_scalar_regional_windows_glue :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  S.GeometryConditions →
  (∀ (K U : Set (Completion.Ambient disk)), IsCompact K → IsOpen U → K ⊆ U →
    ScalarRegionalEstimate G g μ (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' K)) →
  ScalarRegionalEstimate G g μ Set.univ Set.univ := by
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H hGeom hCompact
  classical
  by_cases hex : Nonempty P
  · let q0 := Classical.choice hex
    let region : Bool → Set P := fun side =>
      Subtype.val ⁻¹' (ASDGeometry.openEndMap (d := disk) side ''
        {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
    have hRegion (side : Bool) : IsOpen (region side) := by
      have he : Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
        cases side
        · exact G.innerOpenEnd_openEmbedding
        · exact G.outerOpenEnd_openEmbedding
      exact (he.isOpenMap _ (isOpen_lt continuous_const
        (continuous_subtype_val.comp continuous_snd))).preimage continuous_subtype_val
    have hRead (side : Bool) (q : P) : q ∈ region side ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q := by
      constructor
      · rintro ⟨z,hz,hq⟩
        have hz' : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk) := by
          rw [hq]
          exact q.property
        exact ⟨z,hz',hz,Subtype.ext hq⟩
      · rintro ⟨z,hz,ht,rfl⟩
        exact ⟨z,ht,rfl⟩
    let tail (side : Bool) : Set P := {q | ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk)),
      2 ≤ z.2.val ∧ ASDGeometry.endPoint G side z hz = q}
    have hTail (side : Bool) : ScalarRegionalEstimate G g μ Set.univ (tail side) := by
      by_cases he : ∃ z : UnitS3 × Completion.PositiveTime,
        ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk)
      · obtain ⟨p0,hp0⟩ := he
        let Ω0 := originalNativeEndOpenSlab G side (15/8) (17/8)
        let Ω1 := originalNativeEndOpenSlab G side (7/4) (9/4)
        let inner := ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (15/8) (17/8)
        let outer := ASDGeometry.openEndMap (d := disk) side ''
          {z : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)}
        obtain ⟨C,hC,hCbound⟩ := hCompact inner outer
          (original_actual_ambient_end_closed_slab_isCompact G side (15/8) (17/8) (by norm_num))
          (original_actual_ambient_end_open_slab_isOpen G side (7/4) (9/4))
          (original_actual_end_inner_plateau_subset_open_fixed_plateau side)
        obtain ⟨_,_,hShift⟩ := same_original_raw_actual_time_translated_smooth_regional_H1_L4
          S hGeom q0 0 side (region side) (hRegion side) (hRead side) p0 hp0
        let D : ℝ≥0∞ := ENNReal.rpow (32 * (5 : ℝ≥0∞) * C ^ (4 : ℕ)) (1 / 4)
        have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC))
        refine ⟨D,hD,?_⟩
        intro f h hSmooth hf hh hDiff
        rw [Measure.restrict_univ] at hf hh
        let U (n : ℕ) := originalNativeEndOpenSlab G side ((15/8)+(n : ℝ)/8) ((17/8)+(n : ℝ)/8)
        let V (n : ℕ) := originalNativeEndOpenSlab G side ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8)
        have hLocal (n : ℕ) : eLpNorm f 4 (μ.restrict (U n)) ≤
            C*(eLpNorm f 2 (μ.restrict (V n))+eLpNorm h 2 (μ.restrict (V n))) := by
          let a := (n : ℝ)/8
          have ha : 0 ≤ a := by dsimp [a]; positivity
          obtain ⟨e,he,hSmoothE,hMet,hF,_⟩ := hShift a ha
          have h1source : Ω1 ⊆ e.source := by
            rw [he]
            exact original_native_end_open_slab_subset_original_end G side (region side) (hRead side)
              (7/4) (9/4) (by norm_num)
          have h01 : Ω0 ⊆ Ω1 := original_native_end_open_slab_mono G side _ _ _ _
            (by norm_num) (by norm_num)
          have h0source := h01.trans h1source
          have hO1 : IsOpen Ω1 := original_native_end_open_slab_isOpen G side _ _
          have hO0 : IsOpen Ω0 := original_native_end_open_slab_isOpen G side _ _
          have houter : (Subtype.val ⁻¹' outer : Set P) = Ω1 := rfl
          have hInner : Ω0 ⊆ (Subtype.val ⁻¹' inner : Set P) := by
            rintro q ⟨z,hz,hq⟩
            exact ⟨z,⟨hz.1.le,hz.2.le⟩,hq⟩
          have hMap := original_native_smooth_partial_isometry_preserves_original_metric_volume G g μ
            hGeom.volume (e.restrOpen Ω1 hO1) (by
              change ContMDiffOn (𝓡 4) (𝓡 4) ∞ e (e.source ∩ Ω1)
              exact hSmoothE.mono inter_subset_left) (by
              intro q hq u v
              exact hMet q hq.1 u v)
          have hEImage : Measure.map e (μ.restrict Ω1) = μ.restrict (e '' Ω1) := by
            rw [← OpenPartialHomeomorph.image_source_eq_target (e.restrOpen Ω1 hO1)] at hMap
            change Measure.map e (μ.restrict (e.source ∩ Ω1)) =
              μ.restrict (e '' (e.source ∩ Ω1)) at hMap
            simpa only [Set.inter_eq_right.mpr h1source] using hMap
          have hAe : AEMeasurable e (μ.restrict Ω1) :=
            (e.continuousOn.mono h1source).aemeasurable hO1.measurableSet
          have hCompMem (F : P → ℝ) (hF : MemLp F 2 μ) : MemLp (F ∘ e) 2 (μ.restrict Ω1) := by
            have hMapMem : MemLp F 2 (Measure.map e (μ.restrict Ω1)) := by
              rw [hEImage]
              exact hF.restrict (e '' Ω1)
            exact hMapMem.comp_of_map hAe
          have hpull : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f ∘ e) Ω1 :=
            hSmooth.comp (hSmoothE.mono h1source) (by intro x hx; trivial)
          have hSlope (q : P) (hq : q ∈ Ω1) (v : TangentSpace (𝓡 4) q) :
              ‖mvfderiv (𝓡 4) (f ∘ e) q v‖ ≤ (h ∘ e) q * Real.sqrt (g.tensor q v v) := by
            have hs' := (contMDiffOn_univ.mp hSmooth) (e q)
            have heq := mvfderiv_comp_apply (f := (e : P → P)) (g := f) q
              (hs'.mdifferentiableAt (by simp))
              (((hSmoothE q (h1source hq)).contMDiffAt
                (e.open_source.mem_nhds (h1source hq))).mdifferentiableAt (by simp)) v
            rw [heq,hMet q (h1source hq) v v]
            exact hDiff (e q) (Set.mem_univ _) _
          have hBound := hCbound (f ∘ e) (h ∘ e) (by rwa [houter])
            (by rw [houter]; exact hCompMem f hf)
            (by rw [houter]; exact hCompMem h hh)
            (by rwa [houter])
          rw [houter] at hBound
          have hb := (eLpNorm_mono_measure (f := f ∘ e) (Measure.restrict_mono_set μ hInner)).trans hBound
          rw [original_native_smooth_partial_isometry_open_regional_eLpNorm_comp G g μ hGeom.volume
                e hSmoothE hMet Ω0 hO0 h0source f hf.aestronglyMeasurable 4,
              original_native_smooth_partial_isometry_open_regional_eLpNorm_comp G g μ hGeom.volume
                e hSmoothE hMet Ω1 hO1 h1source f hf.aestronglyMeasurable 2,
              original_native_smooth_partial_isometry_open_regional_eLpNorm_comp G g μ hGeom.volume
                e hSmoothE hMet Ω1 hO1 h1source h hh.aestronglyMeasurable 2,
              original_actual_time_map_image_of_native_open_slab G side a ha e hF (15/8) (17/8) (by norm_num),
              original_actual_time_map_image_of_native_open_slab G side a ha e hF (7/4) (9/4) (by norm_num)] at hb
          exact hb
        have hTailCover : tail side ⊆ ⋃ n : ℕ, U n := by
          rintro q ⟨z,hz,ht,rfl⟩
          obtain ⟨n,hn⟩ := original_actual_native_end_time_at_least_two_has_translated_inner_open_slab
            G side z ht hz
          exact mem_iUnion.mpr ⟨n,hn⟩
        rw [Measure.restrict_univ]
        exact original_countable_regional_H1_L4_bound_by_finite_outer_multiplicity μ U V (tail side)
          hTailCover (fun n => (original_native_end_open_slab_isOpen G side _ _).measurableSet) 5
          (fun q s => original_actual_outer_translated_native_slabs_have_finite_multiplicity G side q s)
          f h hf.aestronglyMeasurable hh.aestronglyMeasurable C hLocal
      · have he' : tail side = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun q hq => by
          obtain ⟨z,hz,_,_⟩ := hq
          exact he ⟨z,hz⟩)
        refine ⟨0,by simp,?_⟩
        intro f h _ _ _ _
        simp [he']
    obtain ⟨A,hA,hAB⟩ := hCompact (originalCompletionCompactBody disk 2) Set.univ
      (original_completion_compact_body_isCompact disk 2) isOpen_univ (Set.subset_univ _)
    choose C hC hCB using hTail
    let region' : Option Bool → Set P := fun i => match i with
      | none => Subtype.val ⁻¹' originalCompletionCompactBody disk 2
      | some e => tail e
    let const : Option Bool → ℝ≥0∞ := fun i => match i with
      | none => A
      | some e => C e
    have hconst (i : Option Bool) : const i ≠ ⊤ := by cases i; exact hA; exact hC _
    have hcover : (Set.univ : Set P) ⊆ ⋃ i ∈ (Finset.univ : Finset (Option Bool)), region' i := by
      intro q _
      by_cases hbody : q.val ∈ originalCompletionCompactBody disk 2
      · exact mem_iUnion.mpr ⟨none,mem_iUnion.mpr ⟨Finset.mem_univ _,hbody⟩⟩
      · obtain ⟨side,z,ht,hzq⟩ := original_completion_outside_compact_body_on_original_open_end
          G 2 (by norm_num) q hbody
        have hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk) := by
          rw [hzq]
          exact q.property
        exact mem_iUnion.mpr ⟨some side,mem_iUnion.mpr ⟨Finset.mem_univ _,z,hz,ht.le,Subtype.ext hzq⟩⟩
    refine ⟨ENNReal.rpow (∑ i : Option Bool, const i ^ (4 : ℕ)) (1 / 4),
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.pow_ne_top (hconst i))),?_⟩
    intro f h hs hf hh hd
    have hLocal (i : Option Bool) (_ : i ∈ (Finset.univ : Finset (Option Bool))) :
        eLpNorm f 4 (μ.restrict (region' i)) ≤
        const i*(eLpNorm f 2 (μ.restrict univ)+eLpNorm h 2 (μ.restrict univ)) := by
      cases i with
      | none => exact hAB f h hs hf hh hd
      | some e => exact hCB e f h hs hf hh hd
    exact original_finite_regional_L4_bound_by_same_norm μ f
      (by rw [Measure.restrict_univ] at hf; exact hf.aestronglyMeasurable)
      Finset.univ region' Set.univ hcover const _ hLocal
  · letI : IsEmpty P := not_nonempty_iff.mp hex
    refine ⟨0,by simp,?_⟩
    intro f h _ _ _ _
    simp

set_option linter.style.haveILetI false in
private theorem scalar_axis_regional_window :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  S.GeometryConditions →
  ∀ (q0 : P) (s : Completion.Surface disk) (W : Set (Completion.Ambient disk)),
    IsOpen W → Completion.surfaceMap disk s ∈ W →
    ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ V ⊆ W ∧
      ScalarRegionalEstimate G g μ (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' V) := by
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H hGeom q0 s W hW hsW
  classical
  let P0 := Completion.surfaceMap disk s
  let C := (S.atlas.charts s).chart
  let U := ASDGeometry.uniformizingSource G ν C
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C
  let πc (z : Off) := ASDAdjoint.coverPoint ν C z
  obtain ⟨χ,V,hχ,hχc,hχU,hFoot,hV,hV0,hVW,hVtarget,hPlateau⟩ :=
    original_axis_every_preimage_cutoff_inside_ambient_open G ν C P0 (S.atlas.covers_surface s)
      ⟨s,rfl⟩ W hW hsW
  let Q := tsupport χ
  have hQ : IsCompact Q := hχc
  have hQU : Q ⊆ ASDGeometry.uniformizingSource G ν (S.metricData.normalCharts s) := by
    rw [← hGeom.atlasReduction.1 s]
    exact hχU
  let Ω : Set P := Subtype.val ⁻¹' W
  let Ω' : Set P := Subtype.val ⁻¹' V
  have hΩ : IsOpen Ω := hW.preimage continuous_subtype_val
  have hΩ' : IsOpen Ω' := hV.preimage continuous_subtype_val
  have hsub : Ω' ⊆ Ω := fun _ hq => hVW hq
  have hTarget : Ω' ⊆ (originalComplementAdaptedChart G C q0).target := by
    rw [original_complement_adapted_chart_target]
    exact fun _ hq => hVtarget hq
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
  let e_i (i : Fin 4) : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ i
  obtain ⟨Dg,hDg,hgBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => originalCoverMetricLinear gc x (e_i i) (e_i i))
      (fun i => (original_cover_metric_pairing_smooth gc (e_i i) (e_i i)).continuous.continuousOn)
  obtain ⟨Dχ,hDχ,hχBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun (_ : Fin 1) x => χ x) (fun _ => hχ.continuous.continuousOn)
  obtain ⟨Dc,hDc,hcBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => fderiv ℝ χ x (e_i i))
    (fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const |>.continuousOn)
  let D := 1+Dc+Dχ+Dχ*Real.sqrt Dg
  have hD : 0 < D := by dsimp [D]; positivity
  have hD0 : Dχ ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD1 : Dc ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD2 : Dχ*Real.sqrt Dg ≤ D := by dsimp [D]; linarith
  have hLower := original_cover_compact_dominated_integral_le_same_native_measure G ν hGeom.metric.1
    S.metricData hGeom.metric.2.1 μ hGeom.volume s q0 Q hQ hQU
  have hUpper := original_same_native_integral_le_compact_cover_integral G ν hGeom.metric.1
    S.metricData hGeom.metric.2.1 μ hGeom.volume s q0 Q hQ hQU
  rw [← hGeom.atlasReduction.1 s] at hLower hUpper
  obtain ⟨c,hc,hl⟩ := hLower
  obtain ⟨L,hL,hu⟩ := hUpper
  obtain ⟨S0,hS0,hSob⟩ := model_real_compact_cutoff_from_l2
  let A0 := ENNReal.ofReal L^(1/4 : ℝ)
  let A1 := ENNReal.ofReal (D/Real.sqrt c)
  refine ⟨V,hV,hV0,hVW,A0*S0*A1,?_ ,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) hS0) ENNReal.ofReal_ne_top
  intro f h hSmooth hf hh hSlope
  let lift (x : Model 4) : ℝ := if hx : x ∈ Off then f (πc ⟨x,hx⟩) else 0
  let cut : Model 4 → ℝ := fun x => χ x * lift x
  have lift_read (z : Off) : lift z.val = f (πc z) := dite_eq_left z.property
  have foot (z : Off) (hz : z.val ∈ Q) : πc z ∈ Ω := hFoot z.val hz
  have germ (z : Off) (hz : z.val ∈ Q) :
      ContDiffAt ℝ ∞ lift z.val ∧
      ∀ i : Fin 4, fderiv ℝ lift z.val (e_i i) =
        mvfderiv (𝓡 4) f (πc z) (ASDAdjoint.coverTangent ν C z (e_i i)) := by
    obtain ⟨e,O,hO,hzO,hOff,_,hLoc⟩ :=
      original_complement_cover_local_differential_data G (Nat.ne_of_gt hGeom.metric.1) C z
    obtain ⟨he,hSmoothE,hReadE⟩ := hLoc z hzO
    have heq : lift =ᶠ[𝓝 z.val] f ∘ (e : Model 4 → P) := by
      filter_upwards [hO.mem_nhds hzO] with x hx
      let w : Off := ⟨x,hOff hx⟩
      change lift w.val = f (e w.val)
      rw [lift_read, (hLoc w hx).1]
    have hF : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ f (πc z) :=
      (hSmooth _ (foot z hz)).contMDiffAt (hΩ.mem_nhds (foot z hz))
    have hF' : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ f (e z.val) := by
      rw [he]
      exact hF
    have hComp : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ (f ∘ (e : Model 4 → P)) z.val :=
      hF'.comp z.val hSmoothE
    refine ⟨hComp.contDiffAt.congr_of_eventuallyEq heq,?_⟩
    intro i
    rw [heq.fderiv_eq]
    calc
      _ = mvfderiv 𝓘(ℝ,Model 4) (f ∘ (e : Model 4 → P)) z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e_i i)) := by
        rw [mvfderiv_eq_fderiv]
        rfl
      _ = _ := (mvfderiv_comp_apply_of_eq (x := z.val) (f := (e : Model 4 → P)) (g := f)
        (hF.mdifferentiableAt (by simp)) (hSmoothE.mdifferentiableAt (by simp)) he _).trans
          (congrArg (mvfderiv (𝓡 4) f (πc z)) (hReadE (e_i i)))
  have hCut : ContDiffOn ℝ ∞ cut originalModelFourOffAxis := by
    intro x hx
    by_cases h : x ∈ Q
    · have hOff : x ∈ Off := by
        change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C
        rw [original_cover_off_axis_is_intersection]
        exact ⟨hχU h,hx⟩
      exact (hχ.contDiffAt.mul (germ ⟨x,hOff⟩ h).1).contDiffWithinAt
    · have he : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      change χ y = 0 at hy
      simp [cut,hy]
  have hCutSupp : tsupport cut ⊆ Q := tsupport_mul_subset_left
  let energy (q : P) := ‖f q‖+‖h q‖
  have hEnergy : MemLp energy 2 (μ.restrict Ω) := hf.norm.add hh.norm
  let N : ℝ≥0∞ := eLpNorm energy 2 (μ.restrict Ω)
  have hN : N ≠ ⊤ := hEnergy.eLpNorm_ne_top
  have hNormE : N ≤ eLpNorm f 2 (μ.restrict Ω)+eLpNorm h 2 (μ.restrict Ω) := by
    exact (eLpNorm_add_le (by norm_num)).trans_eq (by
      rw [eLpNorm_norm _ hf.aestronglyMeasurable,eLpNorm_norm _ hh.aestronglyMeasurable])
  have lower (u : Model 4 → ℝ) (hum : AEStronglyMeasurable u (volume.restrict Q))
      (h : ∀ z : Off, z.val ∈ Q → ‖u z.val‖ ≤ D*energy (πc z)) :
      eLpNorm u 2 (volume.restrict Q) ≤ A1*N := by
    let T := Ω.indicator energy
    have hT : AEStronglyMeasurable T μ :=
      (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hEnergy.aestronglyMeasurable
    have hF : AEMeasurable (fun q => ENNReal.ofReal (D^2*(T q)^2)) μ :=
      ((hT.aemeasurable.pow_const 2).const_mul (D^2)).ennreal_ofReal
    have hI := hl (fun q => ENNReal.ofReal (D^2*(T q)^2)) hF
      (fun x => ENNReal.ofReal (‖u x‖^2)) (by
        intro z hz
        rw [show T (πc z) = energy (πc z) from Set.indicator_of_mem (foot z hz) _]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2)
    have hEq : (∫⁻ q, ENNReal.ofReal (D^2*(T q)^2) ∂μ) =
        ENNReal.ofReal (D^2)*N^2 := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg D)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hL := original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ T hT
      rw [show T = Ω.indicator energy from rfl,eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet] at hL
      simpa only [Real.norm_eq_abs,sq_abs] using hL
    rw [hEq] at hI
    exact original_positive_weighted_L2_square_finite_constant (volume.restrict Q) u hum
      c D hc hD.le N hI
  have cutMem : MemLp cut 2 (volume.restrict Q) := by
    have hAE := original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => ℝ)
      hCut.continuousOn
    have hb := lower cut hAE.restrict (by
      intro z hz
      rw [show cut z.val = χ z.val * f (πc z) by simp [cut,lift_read],norm_mul]
      exact (mul_le_mul_of_nonneg_right ((hχBound 0 z.val hz).trans hD0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hD.le))
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hN))
  have hDifNorm (i : Fin 4) : eLpNorm (fun x => fderiv ℝ cut x (e_i i)) 2 (volume.restrict Q) ≤ A1*N := by
    have hAE := original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => ℝ)
      ((hCut.continuousOn_fderiv_of_isOpen original_model_four_off_axis_isOpen (by simp)).clm_apply
        (continuousOn_const (c := e_i i)))
    apply lower _ hAE.restrict
    intro z hz
    obtain ⟨hs,hr⟩ := germ z hz
    have hDlift : ‖fderiv ℝ lift z.val (e_i i)‖ ≤ ‖h (πc z)‖*Real.sqrt Dg := by
      rw [hr]
      refine (hSlope (πc z) (foot z hz) _).trans ?_
      rw [hgc z]
      change h (πc z) * Real.sqrt (originalCoverMetricLinear gc z.val (e_i i) (e_i i)) ≤ _
      have hme : Real.sqrt (originalCoverMetricLinear gc z.val (e_i i) (e_i i)) ≤ Real.sqrt Dg :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hgBound i z.val hz))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hme (abs_nonneg _))
    change ‖fderiv ℝ (fun x => χ x * lift x) z.val (e_i i)‖ ≤ _
    rw [fderiv_fun_mul (hχ.differentiable (by simp)).differentiableAt (hs.differentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul,lift_read]
    calc
      _ ≤ ‖χ z.val‖*‖fderiv ℝ lift z.val (e_i i)‖ +
          ‖f (πc z)‖*‖fderiv ℝ χ z.val (e_i i)‖ := by
        simpa only [norm_mul] using norm_add_le (χ z.val*fderiv ℝ lift z.val (e_i i))
          (f (πc z)*fderiv ℝ χ z.val (e_i i))
      _ ≤ Dχ*(‖h (πc z)‖*Real.sqrt Dg)+‖f (πc z)‖*Dc := by
        gcongr
        · exact hχBound 0 z.val hz
        · exact hcBound i z.val hz
      _ ≤ D*energy (πc z) := by
        dsimp only [energy]
        nlinarith [mul_le_mul_of_nonneg_right hD2 (norm_nonneg (h (πc z))),
          mul_le_mul_of_nonneg_right hD1 (norm_nonneg (f (πc z)))]
  have h4 : eLpNorm cut 4 volume ≤ S0*(A1*N) :=
    hSob Q hQ cut hCut hCutSupp cutMem _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN) hDifNorm
  let LHS := Ω'.indicator (fun q => ENNReal.ofReal (‖f q‖^4))
  have hM0 : AEStronglyMeasurable f (μ.restrict Ω') :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set μ hsub)
  have hLHS : AEMeasurable LHS μ := (aemeasurable_indicator_iff hΩ'.measurableSet).mpr
    (hM0.norm.aemeasurable.pow_const 4).ennreal_ofReal
  let rhs (x : Model 4) : ℝ≥0∞ := if hx : x ∈ Off then LHS (πc ⟨x,hx⟩) else 0
  have hRead (z : Off) : rhs z.val = LHS (πc z) := dite_eq_left z.property
  have hout (x : Model 4) (_ : x ∈ U) (hx : x ∉ Q) : rhs x = 0 := by
    by_cases hOff : x ∈ Off
    · rw [hRead ⟨x,hOff⟩]
      apply Set.indicator_of_notMem
      intro hΩx
      exact hx (subset_closure (by change χ x ≠ 0; rw [hPlateau ⟨x,hOff⟩ hΩx]; exact one_ne_zero))
    · exact dite_eq_right hOff
  have hUpperA := hu LHS hLHS rhs hRead hout
  have hRhs (x : Model 4) : rhs x ≤ ENNReal.ofReal (‖cut x‖^4) := by
    by_cases hOff : x ∈ Off
    · let z : Off := ⟨x,hOff⟩
      rw [hRead z]
      by_cases hv : πc z ∈ Ω'
      · simp only [LHS,Set.indicator_of_mem hv]
        have hEq : cut x = f (πc z) := by
          change χ x * lift z.val = _
          rw [lift_read,hPlateau z hv,one_mul]
        rw [hEq]
      · simp [LHS,Set.indicator_of_notMem hv]
    · rw [show rhs x = 0 from dite_eq_right hOff]
      exact zero_le
  have hx : (∫⁻ q in Ω', ENNReal.ofReal (‖f q‖^4) ∂μ) ≤
      ENNReal.ofReal L * eLpNorm cut 4 volume ^ 4 := by
    calc
      _ = ∫⁻ q in (originalComplementAdaptedChart G C q0).target, LHS q ∂μ := by
        rw [lintegral_indicator hΩ'.measurableSet, Measure.restrict_restrict hΩ'.measurableSet,
          Set.inter_eq_left.mpr hTarget]
      _ ≤ ENNReal.ofReal L*(∫⁻ z in Q, rhs z) := hUpperA
      _ ≤ ENNReal.ofReal L*(∫⁻ z, ENNReal.ofReal (‖cut z‖^4)) := by
        exact mul_le_mul_of_nonneg_left
          ((lintegral_mono hRhs).trans (lintegral_mono' Measure.restrict_le_self le_rfl)) zero_le
      _ = _ := by rw [original_lintegral_norm_fourth_eq_eLpNorm_fourth _ _
        (original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => ℝ) hCut.continuousOn)]
  calc
    _ ≤ A0*eLpNorm cut 4 volume :=
      original_fourth_moment_bound_controls_same_L4_norm _ _ hM0 _ _ hx
    _ ≤ A0*(S0*(A1*N)) := by gcongr
    _ ≤ A0*(S0*(A1*(eLpNorm f 2 (μ.restrict Ω)+eLpNorm h 2 (μ.restrict Ω)))) := by gcongr
    _ = _ := by simp only [mul_assoc,Ω]

set_option linter.style.haveILetI false in
private theorem scalar_regular_regional_window :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  S.GeometryConditions →
  ∀ (a : P) (W : Set (Completion.Ambient disk)), IsOpen W → a.val ∈ W →
    ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ a.val ∈ V ∧ V ⊆ W ∧
      ScalarRegionalEstimate G g μ (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' V) := by
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hGeom a W hW haW
  classical
  let Ω : Set P := Subtype.val ⁻¹' W
  have hΩ : IsOpen Ω := hW.preimage continuous_subtype_val
  obtain ⟨χ,V,hχ,hc,hD,hFoot,hV,ha,hVW,hVsrc,hPlateau⟩ :=
    original_regular_point_has_chart_cutoff_inside_native_open E J a Ω hΩ haW
  let e := extChartAt (𝓡 4) a
  let Q := tsupport χ
  have hQ : IsCompact Q := hc
  have hQT : Q ⊆ e.target := fun z hz => (hD hz).1
  let out : Set (Completion.Ambient disk) := Subtype.val '' V
  have hOut : IsOpen out := G.complementOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hPre : (Subtype.val ⁻¹' out : Set P) = V := by
    ext q
    constructor
    · rintro ⟨w,hw,heq⟩
      exact (Subtype.ext heq : w = q) ▸ hw
    · intro hq
      exact ⟨q,hq,rfl⟩
  let Foot := e.source ∩ e ⁻¹' Q
  let μQ := μ.restrict Foot
  have hqMap : Measure.map e μQ = PhysicalChartL2Comparison.chartWeighted G g a Q :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hGeom.volume Q hQ hQT
  obtain ⟨lo,hi,hlo,hhi,_,hMeasureLow,hMeasureHigh⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ hQT
  rw [← hqMap,PhysicalChartL2Comparison.chartLebesgue_full_value] at hMeasureLow hMeasureHigh
  have hFootΩ : Foot ⊆ Ω := by
    rintro q ⟨hq,hqQ⟩
    have hp := hFoot (e q) hqQ
    rwa [e.left_inv hq] at hp
  have hVF : V ⊆ Foot := by
    intro q hq
    refine ⟨hVsrc hq,subset_closure ?_⟩
    change χ (e q) ≠ 0
    rw [hPlateau q hq]
    exact one_ne_zero
  have heM : AEMeasurable e μQ :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  letI := G.ambientT2
  have hFootCompact : IsCompact Foot := by
    have heq : Foot = e.symm '' Q := by
      ext x
      constructor
      · rintro ⟨hx,hxQ⟩
        exact ⟨e x,hxQ,e.left_inv hx⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨e.map_target (hQT hz),?_⟩
        change e (e.symm z) ∈ Q
        rwa [e.right_inv (hQT hz)]
    rw [heq]
    exact hQ.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQT)
  have hQae : ∀ᵐ q ∂μQ, q ∈ Foot := ae_restrict_mem hFootCompact.measurableSet
  let e_i (i : Fin 4) : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ i
  obtain ⟨Dg,hDg,hgBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => g.tensor (e.symm x) (chartFrame a x i) (chartFrame a x i))
    (fun i => ((g.coefficients_smooth a i i).mono hQT).continuousOn)
  obtain ⟨Dχ,hDχ,hχBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun (_ : Fin 1) x => χ x) (fun _ => hχ.continuous.continuousOn)
  obtain ⟨Dc,hDc,hcBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => fderiv ℝ χ x (e_i i))
    (fun i => ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  let D := 1+Dc+Dχ+Dχ*Real.sqrt Dg
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD0 : Dχ ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD1 : Dc ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD2 : Dχ*Real.sqrt Dg ≤ D := by dsimp [D]; linarith
  obtain ⟨S0,hS0,hSob⟩ := model_real_compact_cutoff_from_l2
  let A0 := ENNReal.ofReal hi^(1/4 : ℝ)
  let A1 := ENNReal.ofReal (D/Real.sqrt lo)
  refine ⟨out,hOut,⟨a,ha,rfl⟩,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact hVW hq
  rw [hPre]
  refine ⟨A0*S0*A1,?_,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) hS0) ENNReal.ofReal_ne_top
  intro f h hSmooth hf hh hSlope
  let lift := f ∘ e.symm
  let cut : Model 4 → ℝ := fun x => χ x * lift x
  have hLift (z : Model 4) (hz : z ∈ Q) :
      ContDiffAt ℝ ∞ lift z ∧
      ∀ i : Fin 4, fderiv ℝ lift z (e_i i) =
        mvfderiv (𝓡 4) f (e.symm z) (chartFrame a z i) := by
    have hF := (hSmooth _ (hFoot z hz)).contMDiffAt (hΩ.mem_nhds (hFoot z hz))
    have hE := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a) z (hQT hz)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds (hQT hz))
    refine ⟨(hF.comp z hE).contDiffAt,?_⟩
    intro i
    have hd := mvfderiv_comp_apply (f := (e.symm : Model 4 → P)) (g := f) z
      (hF.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e_i i))
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hd
    exact hd
  have hCutGlobal : ContDiff ℝ ∞ cut := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Q
    · exact hχ.contDiffAt.mul (hLift x hx).1
    · have he : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      change χ y = 0 at hy
      simp [cut,hy]
  let energy (q : P) := ‖f q‖+‖h q‖
  have hEnergy : MemLp energy 2 (μ.restrict Ω) := hf.norm.add hh.norm
  let N : ℝ≥0∞ := eLpNorm energy 2 (μ.restrict Ω)
  have hN : N ≠ ⊤ := hEnergy.eLpNorm_ne_top
  have hNormE : N ≤ eLpNorm f 2 (μ.restrict Ω)+eLpNorm h 2 (μ.restrict Ω) := by
    exact (eLpNorm_add_le (by norm_num)).trans_eq (by
      rw [eLpNorm_norm _ hf.aestronglyMeasurable,eLpNorm_norm _ hh.aestronglyMeasurable])
  have lower (u : Model 4 → ℝ) (hum : Continuous u)
      (h : ∀ z ∈ Q, ‖u z‖ ≤ D*energy (e.symm z)) :
      eLpNorm u 2 (volume.restrict Q) ≤ A1*N := by
    have hI : ENNReal.ofReal lo*(∫⁻ z in Q, ENNReal.ofReal (‖u z‖^2)) ≤
        ENNReal.ofReal (D^2)*N^2 := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal (‖u z‖^2) ∂(ENNReal.ofReal lo • volume.restrict Q) := by
          rw [lintegral_smul_measure]
          rfl
        _ ≤ ∫⁻ z, ENNReal.ofReal (‖u z‖^2) ∂(Measure.map e μQ) :=
          lintegral_mono' hMeasureLow le_rfl
        _ = ∫⁻ q, ENNReal.ofReal (‖u (e q)‖^2) ∂μQ :=
          lintegral_map' (hum.measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable heM
        _ ≤ ∫⁻ q, ENNReal.ofReal (D^2*(energy q)^2) ∂μQ := by
          apply lintegral_mono_ae
          filter_upwards [hQae] with q hq
          have hb := h (e q) hq.2
          rw [e.left_inv hq.1] at hb
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ ≤ ∫⁻ q, ENNReal.ofReal (D^2*(energy q)^2) ∂(μ.restrict Ω) :=
          lintegral_mono' (Measure.restrict_mono_set μ hFootΩ) le_rfl
        _ = _ := by
          simp_rw [ENNReal.ofReal_mul (sq_nonneg D)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          simpa only [Real.norm_eq_abs,sq_abs] using
            original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq _ energy hEnergy.aestronglyMeasurable
    exact original_positive_weighted_L2_square_finite_constant (volume.restrict Q) u
      hum.aestronglyMeasurable lo D hlo hDpos.le N hI
  have hCutMem : MemLp cut 2 (volume.restrict Q) := by
    have hb := lower cut hCutGlobal.continuous (by
      intro z hz
      unfold cut
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right ((hχBound 0 z hz).trans hD0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hDpos.le))
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hN))
  have hDifNorm (i : Fin 4) : eLpNorm (fun x => fderiv ℝ cut x (e_i i)) 2 (volume.restrict Q) ≤ A1*N := by
    apply lower _ ((hCutGlobal.continuous_fderiv (by simp)).clm_apply continuous_const)
    intro z hz
    obtain ⟨hs,hr⟩ := hLift z hz
    have hDlift : ‖fderiv ℝ lift z (e_i i)‖ ≤ ‖h (e.symm z)‖*Real.sqrt Dg := by
      rw [hr]
      refine (hSlope (e.symm z) (hFoot z hz) _).trans ?_
      have hm : Real.sqrt (g.tensor (e.symm z) (chartFrame a z i) (chartFrame a z i)) ≤ Real.sqrt Dg :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hgBound i z hz))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    change ‖fderiv ℝ (fun x => χ x * lift x) z (e_i i)‖ ≤ _
    rw [fderiv_fun_mul (hχ.differentiable (by simp)).differentiableAt (hs.differentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    calc
      _ ≤ ‖χ z‖*‖fderiv ℝ lift z (e_i i)‖ +
          ‖f (e.symm z)‖*‖fderiv ℝ χ z (e_i i)‖ := by
        simpa only [norm_mul,lift,Function.comp_apply] using norm_add_le (χ z*fderiv ℝ lift z (e_i i))
          (f (e.symm z)*fderiv ℝ χ z (e_i i))
      _ ≤ Dχ*(‖h (e.symm z)‖*Real.sqrt Dg)+‖f (e.symm z)‖*Dc := by
        gcongr
        · exact hχBound 0 z hz
        · exact hcBound i z hz
      _ ≤ D*energy (e.symm z) := by
        dsimp only [energy]
        nlinarith [mul_le_mul_of_nonneg_right hD2 (norm_nonneg (h (e.symm z))),
          mul_le_mul_of_nonneg_right hD1 (norm_nonneg (f (e.symm z)))]
  have h4 := hSob Q hQ cut hCutGlobal.contDiffOn tsupport_mul_subset_left hCutMem
    (A1*N) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN) hDifNorm
  have hUp : (∫⁻ q in V, ENNReal.ofReal (‖f q‖^4) ∂μ) ≤
      ENNReal.ofReal hi * eLpNorm cut 4 volume^4 := by
    calc
      _ = ∫⁻ q in V, ENNReal.ofReal (‖cut (e q)‖^4) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hV.measurableSet] with q hq
        change ENNReal.ofReal (‖f q‖^4) =
          ENNReal.ofReal (‖χ (e q) * f (e.symm (e q))‖^4)
        rw [hPlateau q hq, e.left_inv (hVsrc hq), one_mul]
      _ ≤ ∫⁻ q, ENNReal.ofReal (‖cut (e q)‖^4) ∂μQ :=
        lintegral_mono' (Measure.restrict_mono_set μ hVF) le_rfl
      _ = ∫⁻ z, ENNReal.ofReal (‖cut z‖^4) ∂(Measure.map e μQ) :=
        (lintegral_map' (hCutGlobal.continuous.measurable.norm.pow_const 4).ennreal_ofReal.aemeasurable heM).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖cut z‖^4) ∂(ENNReal.ofReal hi • volume) :=
        lintegral_mono' (hMeasureHigh.trans (smul_le_smul_left _ Measure.restrict_le_self)) le_rfl
      _ = _ := by
        rw [lintegral_smul_measure,smul_eq_mul,original_lintegral_norm_fourth_eq_eLpNorm_fourth _ _
          hCutGlobal.continuous.aestronglyMeasurable]
  have hFV := hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set μ hVW)
  calc
    _ ≤ A0*eLpNorm cut 4 volume :=
      original_fourth_moment_bound_controls_same_L4_norm _ _ hFV _ _ hUp
    _ ≤ A0*(S0*(A1*N)) := by gcongr
    _ ≤ A0*(S0*(A1*(eLpNorm f 2 (μ.restrict Ω)+eLpNorm h 2 (μ.restrict Ω)))) := by gcongr
    _ = _ := by simp only [mul_assoc,Ω]

set_option linter.style.haveILetI false in
private theorem original_scalar_compact_chart_estimate :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  S.GeometryConditions →
  ∀ (W U : Set (Completion.Ambient disk)), IsCompact W → IsOpen U → W ⊆ U →
    ScalarRegionalEstimate G g μ (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' W) := by
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H hGeom K U hK hU hKU
  classical
  by_cases hP : Nonempty P
  · let q0 := Classical.choice hP
    let A : Set P := Subtype.val ⁻¹' U
    have hA : IsOpen A := hU.preimage continuous_subtype_val
    have hLocal (x : K) : ∃ V : Set (Completion.Ambient disk),
        IsOpen V ∧ x.val ∈ V ∧ V ⊆ U ∧ ScalarRegionalEstimate G g μ A (Subtype.val ⁻¹' V) := by
      by_cases hx : x.val ∈ range (Completion.surfaceMap disk)
      · obtain ⟨s,hs⟩ := hx
        obtain ⟨V,hV,hx,hVU,hb⟩ := scalar_axis_regional_window S hGeom q0 s U hU (hs ▸ hKU x.property)
        exact ⟨V,hV,hs ▸ hx,hVU,hb⟩
      · let a : P := ⟨x.val,hx⟩
        exact scalar_regular_regional_window S hGeom a U hU (hKU x.property)
    choose V hV hx hVU hB using hLocal
    choose C hC hBound using hB
    have hcover : K ⊆ ⋃ x : K, V x := fun _ hxK => mem_iUnion.mpr ⟨⟨_,hxK⟩,hx ⟨_,hxK⟩⟩
    obtain ⟨t,ht⟩ := hK.elim_finite_subcover V hV hcover
    refine ⟨(∑ x ∈ t, C x^4)^(1/4 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.sum_ne_top.mpr fun i _ => ENNReal.pow_ne_top (hC i)),?_⟩
    intro f h hSmooth hf hh hd
    let B : Set P := Subtype.val ⁻¹' K
    have hBA : B ⊆ A := fun _ hq => hKU hq
    have hVC (i : K) : (Subtype.val ⁻¹' V i : Set P) ⊆ A := fun _ hx => hVU i hx
    have hCov : B ⊆ ⋃ i ∈ t, (Subtype.val ⁻¹' V i : Set P) := by
      intro q hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hq)
      obtain ⟨hit,hiq⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hit,hiq⟩⟩
    have hglue := original_finite_regional_L4_bound_by_same_norm (μ.restrict A)
      f hf.aestronglyMeasurable t (fun i => Subtype.val ⁻¹' V i) B hCov C
      (eLpNorm f 2 (μ.restrict A)+eLpNorm h 2 (μ.restrict A)) (by
        intro i hi
        rw [Measure.restrict_restrict_of_subset (hVC i)]
        exact hBound i f h hSmooth hf hh hd)
    rwa [Measure.restrict_restrict_of_subset hBA] at hglue
  · letI : IsEmpty P := not_nonempty_iff.mp hP
    refine ⟨0,by simp,?_⟩
    intro f h _ _ _ _
    simp

private theorem finite_real_pairing_bound {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a b : ι → X) :
    ‖∑ i, inner ℝ (a i) (b i)‖ ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  calc
    _ ≤ ∑ i, ‖inner ℝ (a i) (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * ‖b i‖ := Finset.sum_le_sum (fun i _ => norm_inner_le_norm _ _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private theorem finite_skew_pairing_cancel {ι σ X : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : σ → σ → ℝ) (hc : ∀ i j, c i j = -c j i) (a : (ι → σ) → X) (s : ι) :
    (∑ w : ι → σ, ∑ l : σ, c (w s) l * inner ℝ (a w) (a (Function.update w s l))) = 0 := by
  let swap : ((ι → σ) × σ) → ((ι → σ) × σ) :=
    fun p => (Function.update p.1 s p.2,p.1 s)
  have hInv : Function.Involutive swap := by
    rintro ⟨w,l⟩
    apply Prod.ext
    · funext i
      by_cases hi : i = s
      · subst i
        simp [swap]
      · simp [swap,Function.update_of_ne hi]
    · simp [swap]
  let e := hInv.toPerm
  let f (p : (ι → σ) × σ) := c (p.1 s) p.2 *
    inner ℝ (a p.1) (a (Function.update p.1 s p.2))
  have hf (p : (ι → σ) × σ) : f (e p) = -f p := by
    have he : e (e p) = p := hInv p
    have ha : Function.update (e p).1 s (e p).2 = p.1 := congrArg Prod.fst he
    have hb : (e p).1 s = p.2 := by simp [e,swap]
    change c ((e p).1 s) (e p).2 * inner ℝ (a (e p).1) (a (Function.update (e p).1 s (e p).2)) = _
    rw [ha,hb,show (e p).2 = p.1 s from rfl,hc p.2 (p.1 s),neg_mul,real_inner_comm]
    rfl
  have hsum : (∑ p, f p) = -(∑ p, f p) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv e f (fun p => -f p) (fun p => by rw [hf,neg_neg])
  change (∑ w, ∑ l, f (w,l)) = 0
  rw [← Fintype.sum_prod_type f]
  linarith

private theorem finite_real_sum_mvfderiv
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    {ι : Type*} [Fintype ι] (f : ι → P → ℝ) (q : P) (v : TangentSpace (𝓡 4) q)
    (hd : ∀ i, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (f i) q) :
    mvfderiv (𝓡 4) (fun x => ∑ i, f i x) q v = ∑ i, mvfderiv (𝓡 4) (f i) q v := by
  classical
  have h (I : Finset ι) :
      HasMFDerivAt (𝓡 4) 𝓘(ℝ,ℝ) (fun x => ∑ i ∈ I, f i x) q
        (∑ i ∈ I, mvfderiv (𝓡 4) (f i) q) := by
    induction I using Finset.induction_on with
    | empty =>
      simpa using (hasMFDerivAt_const (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ)) (c := (0:ℝ)) (x := q))
    | insert i I hi ih =>
      have hForm : (fun x => ∑ j ∈ insert i I, f j x) = f i + (fun x => ∑ j ∈ I, f j x) := by
        funext x
        exact Finset.sum_insert hi
      rw [hForm,Finset.sum_insert hi]
      exact (hd i).hasMFDerivAt.add ih
  exact (congrArg (fun A : TangentSpace (𝓡 4) q →L[ℝ] ℝ => A v) (h Finset.univ).mfderiv).trans
    (sum_apply _ _ _)

private theorem frobenius_bracket_is_orthogonal
    (B : SU2Model →L[ℂ] SU2Model) (hB : B.adjoint = -B)
    (T : ASDWeightedGauge.EndModel) :
    inner ℝ T (show ASDWeightedGauge.EndModel from B.comp (ASDAdjoint.FrobeniusEnd.toEnd _ T) -
      (ASDAdjoint.FrobeniusEnd.toEnd _ T).comp B) = 0 := by
  let Tr (U : SU2Model →L[ℂ] SU2Model) := LinearMap.trace ℂ SU2Model U.toLinearMap
  have hRe (U : SU2Model →L[ℂ] SU2Model) : (Tr U.adjoint).re = (Tr U).re := by
    simp only [Tr,LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℂ),
      ← Complex.reCLM_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let w := EuclideanSpace.basisFun (Fin 2) ℂ i
    change (inner ℂ w (U.adjoint w)).re = (inner ℂ w (U w)).re
    rw [U.adjoint_inner_right]
    have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (U w) w)
    exact h.symm.trans (Complex.conj_re (inner ℂ w (U w)))
  have hneg (U : SU2Model →L[ℂ] SU2Model) (hU : U.adjoint = -U) : (Tr U).re = 0 := by
    have h := hRe U
    rw [hU] at h
    change (LinearMap.trace ℂ SU2Model (-U.toLinearMap)).re = _ at h
    rw [map_neg,Complex.neg_re] at h
    linarith
  let U := ASDAdjoint.FrobeniusEnd.toEnd _ T
  have hleft : ((U.adjoint.comp B).comp U).adjoint = -((U.adjoint.comp B).comp U) := by
    simp [hB,ContinuousLinearMap.comp_assoc]
  have hright : (Tr ((U.adjoint.comp U).comp B)).re = 0 := by
    let Q := U.adjoint.comp U
    have hQ : Q.adjoint = Q := by simp [Q]
    have ht := hRe (Q.comp B)
    rw [ContinuousLinearMap.adjoint_comp,hB,hQ,ContinuousLinearMap.neg_comp] at ht
    have hcomm : Tr (B.comp Q) = Tr (Q.comp B) := by
      change LinearMap.trace ℂ SU2Model (B.toLinearMap * Q.toLinearMap) =
        LinearMap.trace ℂ SU2Model (Q.toLinearMap * B.toLinearMap)
      exact LinearMap.trace_mul_comm ℂ B.toLinearMap Q.toLinearMap
    change (LinearMap.trace ℂ SU2Model (-(B.comp Q).toLinearMap)).re = _ at ht
    rw [map_neg,Complex.neg_re,show LinearMap.trace ℂ SU2Model (B.comp Q).toLinearMap =
      Tr (Q.comp B) from hcomm] at ht
    linarith
  change (inner ℂ T (show ASDWeightedGauge.EndModel from B.comp U - U.comp B)).re = 0
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change ((1 / 2 : ℂ) * Tr (U.adjoint.comp (B.comp U-U.comp B))).re = 0
  rw [ContinuousLinearMap.comp_sub,← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc]
  have hsub (P Q : SU2Model →L[ℂ] SU2Model) : Tr (P-Q) = Tr P-Tr Q := by
    exact (LinearMap.trace ℂ SU2Model).map_sub P.toLinearMap Q.toLinearMap
  rw [hsub,Complex.mul_re,Complex.sub_re,hneg _ hleft,hright]
  norm_num

open private originalFiberSmooth frameSet frameSet_self frameSet_open actualFrame frameVector frameVector_smoothOn
  gamma coordinate coordinate_action endCoordinates_smoothAt localEndD localEndD_derivativeAction
  original_connection_frame_formula fullBracketValue modelToEnd recoverFull gammaForm fullBracketBilinear
  from KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
open private trace_conjugation from KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

private theorem norm_sq_mvfderiv {P X : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : P → X) (q : P) (v : TangentSpace (𝓡 4) q)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,X) f q) :
    mvfderiv (𝓡 4) (fun x => ‖f x‖^2) q v =
      2 * inner ℝ (f q) (mvfderiv (𝓡 4) f q v) := by
  have hSmooth : ContDiff ℝ 1 (fun x : X => ‖x‖^2) := contDiff_norm_sq ℝ
  let Q (x : X) := ‖x‖^2
  have h := mvfderiv_comp_apply (f := f) (g := Q) q
    ((hSmooth.differentiable (by simp) (f q)).mdifferentiableAt) hf v
  change mvfderiv (𝓡 4) (Q ∘ f) q v = _
  rw [h,mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,fderiv_norm_sq_apply]
  simp only [two_nsmul,two_mul,add_apply,innerSL_apply_apply,mvfderiv,
    ContinuousLinearMap.comp_apply]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 750000 in
private theorem native_end_connection_gamma_is_skew
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q), (gamma E A q q v).adjoint = -(gamma E A q q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A q v
  letI := originalFiberSmooth E
  let U := frameSet E q
  have hU : IsOpen U := frameSet_open E q
  have hq : q ∈ U := frameSet_self E q
  let R (w : SU2Model) := frameVector E q w
  have hR (w : SU2Model) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (⟨x,R w x⟩ : TotalSpace SU2Model E.Fiber)) U :=
    frameVector_smoothOn E q w
  have hc (w : SU2Model) (x : ASDGeometry.Complement G) : actualFrame E q x (R w x) = w := by
    change actualFrame E q x ((actualFrame E q x).symm w) = w
    exact (actualFrame E q x).apply_symm_apply w
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro w z
  obtain ⟨s,hs,heqs⟩ := original_local_smooth_section_has_global_germ
    (F := SU2Model) (V := E.Fiber) U hU q hq (R w) (hR w)
  obtain ⟨t,ht,heqt⟩ := original_local_smooth_section_has_global_germ
    (F := SU2Model) (V := E.Fiber) U hU q hq (R z) (hR z)
  have hsval : (fun x => actualFrame E q x (s x)) =ᶠ[𝓝 q] (fun _ => w) := by
    filter_upwards [heqs] with x hx
    rw [hx,hc]
  have htval : (fun x => actualFrame E q x (t x)) =ᶠ[𝓝 q] (fun _ => z) := by
    filter_upwards [heqt] with x hx
    rw [hx,hc]
  have hsF := original_connection_frame_formula E A q q hq s hs.contMDiffOn v
  have htF := original_connection_frame_formula E A q q hq t ht.contMDiffOn v
  have hsD : mvfderiv (𝓡 4) (fun x => actualFrame E q x (s x)) q v = 0 := by
    simp [mvfderiv,hsval.mfderiv_eq]
  have htD : mvfderiv (𝓡 4) (fun x => actualFrame E q x (t x)) q v = 0 := by
    simp [mvfderiv,htval.mfderiv_eq]
  rw [hsD,zero_add,hsval.eq_of_nhds] at hsF
  rw [htD,zero_add,htval.eq_of_nhds] at htF
  have hPair : (fun x => E.Hermitian x (s x) (t x)) =ᶠ[𝓝 q] fun _ => inner ℂ w z := by
    filter_upwards [hsval,htval] with x hx hx'
    rw [← hx,← hx']
    exact ((actualFrame E q x).inner_map_map _ _).symm
  have h := A.property.2.1 s t hs ht q v
  have hPairD : mvfderiv (𝓡 4) (fun x => E.Hermitian x (s x) (t x)) q v = 0 := by
    simp [mvfderiv,hPair.mfderiv_eq]
  rw [hPairD] at h
  change 0 = inner ℂ (A.val.val s q v) (t q) + inner ℂ (s q) (A.val.val t q v) at h
  rw [← (actualFrame E q q).inner_map_map (A.val.val s q v) (t q),
    ← (actualFrame E q q).inner_map_map (s q) (A.val.val t q v),
    hsF,htF,hsval.eq_of_nhds,htval.eq_of_nhds] at h
  rw [neg_apply,inner_neg_left]
  linear_combination h

set_option maxHeartbeats 750000 in
set_option linter.style.haveILetI false in
private theorem native_end_section_norm_square_derivative :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  let A := S.reference;
  let D := S.nativeEnd;
  ∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H T →
    (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ‖T q‖^2)) ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : P => ‖T x‖^2) q v = 2 * inner ℝ (T q) (D.val T q v) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H A D T hT
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let C := coordinate E
  have hNorm (a q : P) (x : W q) : ‖C a q x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
      ASDAdjoint.FrobeniusEnd.inner_eq_trace,ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    change Complex.re ((1/2:ℂ) * LinearMap.trace ℂ SU2Model
      (((actualFrame E a q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ x)).adjoint.comp
        ((actualFrame E a q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ x))).toLinearMap) = _
    rw [trace_conjugation E (actualFrame E a q)]
    rfl
  have hInner (a q : P) (x y : W q) : inner ℝ (C a q x) (C a q y) = inner ℝ x y :=
    (show W q →ₗᵢ[ℝ] F from
      { toLinearMap := (C a q).toLinearMap
        norm_map' := fun z => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hNorm a q z) }).inner_map_map x y
  have hSmooth (q : P) : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ (fun x => C q x (T x)) q :=
    endCoordinates_smoothAt E H q q (frameSet_self E q) T ∞ le_rfl (hT q)
  refine ⟨?_,?_⟩
  · intro q
    have hN : ContDiff ℝ ∞ (fun t : F => ‖t‖^2) := contDiff_norm_sq ℝ
    exact (hN.contMDiff.contMDiffAt.comp q (hSmooth q)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (hNorm q x (T x)).symm)
  · intro q v
    have heq : (fun x : P => ‖T x‖ ^ 2) = fun x => ‖C q x (T x)‖ ^ 2 :=
      funext fun x => (hNorm q x (T x)).symm
    have hAct : D.val T q v = localEndD E A q T q v := by
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨s,hs,hsq⟩ := original_global_smooth_rank_two_section_with_value E q w
      rw [← hsq]
      change (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (D.val T q v)) (s q) =
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (localEndD E A q T q v)) (s q)
      exact (D.property.2 T s hT hs q v).trans
        (localEndD_derivativeAction E H A q q (frameSet_self E q) T s hT hs v).symm
    have hD : C q q (D.val T q v) =
        mvfderiv (𝓡 4) (fun x => C q x (T x)) q v +
          fullBracketValue (gamma E A q q v) (C q q (T q)) := by
      rw [hAct]
      change C q q ((C q q).symm (mvfderiv (𝓡 4) (fun x => C q x (T x)) q v +
        fullBracketValue (gamma E A q q v) (C q q (T q)))) = _
      exact (C q q).apply_symm_apply _
    rw [heq,norm_sq_mvfderiv _ q v ((hSmooth q).mdifferentiableAt (by simp)),← hInner q q,hD,inner_add_right]
    rw [show inner ℝ (C q q (T q))
          (fullBracketValue (gamma E A q q v) (C q q (T q))) = 0 from
        frobenius_bracket_is_orthogonal _ (native_end_connection_gamma_is_skew E A q v) _,
      add_zero]

set_option maxHeartbeats 750000 in
private theorem finite_contraction_norm_bound {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ι → ℝ) (a : ι → X) :
    ‖∑ i, c i • a i‖ ≤
      Real.sqrt (∑ i, (c i)^2) * Real.sqrt (∑ i, ‖a i‖^2) := by
  calc
    _ ≤ ∑ i, ‖c i • a i‖ := norm_sum_le _ _
    _ = ∑ i, |c i| * ‖a i‖ := by simp [norm_smul,Real.norm_eq_abs]
    _ ≤ _ := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i => |c i|) (fun i => ‖a i‖)

private def prepend_word_equiv (p : ℕ) :
    (Fin 4 × (Fin p → Fin 4)) ≃ (Fin (p+1) → Fin 4) where
  toFun z := Fin.cons z.1 z.2
  invFun w := (w 0,fun i => w i.succ)
  left_inv z := by ext <;> simp
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

set_option linter.style.haveILetI false in
private theorem native_end_tensor_contraction_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ)
      (B : OrthonormalBasis (Fin 4) ℝ (PhysicalTangentMetric.PhysicalTangent g q))
      (N : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) (p+1))
      (v : TangentSpace (𝓡 4) q),
    Real.sqrt (∑ w : Fin p → Fin 4, ‖N q (Fin.cons v
      (fun i => PhysicalTangentMetric.PhysicalTangent.toNative g q (B (w i))))‖ ^ 2) ≤
      ‖CFCMetricReadout.originalTensorReadout ASDWeightedGauge.EndModel g q
        ASDWeightedGauge.endCoefficientBasis (N q)‖ * Real.sqrt (g.tensor q v v) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g q p B N v
  let τ := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let z := τ.symm v
  let c (l : Fin 4) := B.repr z l
  let f (w : Fin p → Fin 4) := fun i => τ (B (w i))
  let n (w : Fin p → Fin 4) (i : Fin 4) := N q (Fin.cons (τ (B i)) (f w))
  let a (w : Fin p → Fin 4) := N q (Fin.cons v (f w))
  have hv : v = ∑ l : Fin 4, c l • τ (B l) := by
    calc
      v = τ z := (τ.apply_symm_apply v).symm
      _ = τ (∑ l : Fin 4, c l • B l) := congrArg τ (B.sum_repr z).symm
      _ = _ := by simp only [map_sum,map_smul]
  have hsum (w : Fin p → Fin 4) : a w = ∑ i, c i • n w i := by
    let args (u : TangentSpace (𝓡 4) q) : Fin (p+1) → TangentSpace (𝓡 4) q :=
      Fin.cons u (f w)
    have he (u : TangentSpace (𝓡 4) q) : args u = Function.update (args v) 0 u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [args]
      · simp [args]
    change (N q).toMultilinearMap (args v) = _
    rw [he]
    nth_rw 2 [hv]
    rw [(N q).toMultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(N q).toMultilinearMap.map_update_smul,← he]
    rfl
  have hc : (∑ l : Fin 4, (c l)^2) = g.tensor q v v := by
    have h := PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g g q z
    change ‖z‖^2 = g.tensor q v v at h
    rw [← h,← B.repr.norm_map z,EuclideanSpace.real_norm_sq_eq]
  let R := CFCMetricReadout.originalTensorReadout ASDWeightedGauge.EndModel g q
    ASDWeightedGauge.endCoefficientBasis (N q)
  have hR : (∑ w : Fin p → Fin 4, ∑ i : Fin 4, ‖n w i‖^2) = ‖R‖^2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq _ g q _ B (N q)]
    let fsum (a : Fin 4 × (Fin p → Fin 4)) := ‖n a.2 a.1‖^2
    change (∑ w, ∑ i, fsum (i,w)) = _
    rw [Finset.sum_comm,← Fintype.sum_prod_type fsum]
    exact Fintype.sum_equiv (prepend_word_equiv p) _ _ (fun s => by
      rcases s with ⟨i,w⟩
      let word : Fin (p+1) → Fin 4 := Fin.cons i w
      have he : (fun j => τ (B (word j))) = Fin.cons (τ (B i)) (f w) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> rfl
      change ‖n w i‖^2 = ‖N q (fun j => τ (B (word j)))‖^2
      rw [he])
  have hPoint (w : Fin p → Fin 4) : ‖a w‖^2 ≤ g.tensor q v v * ∑ i, ‖n w i‖^2 := by
    have hg : 0 ≤ g.tensor q v v := hc ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hs : 0 ≤ ∑ i, ‖n w i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := finite_contraction_norm_bound c (n w)
    rw [← hsum w,hc] at h
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,Real.sq_sqrt hg,Real.sq_sqrt hs] at h₂
    exact h₂
  change Real.sqrt (∑ w, ‖a w‖^2) ≤ ‖R‖ * Real.sqrt (g.tensor q v v)
  have h := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hPoint w)
  rw [← Finset.mul_sum,hR,mul_comm] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg ‖R‖),Real.sqrt_sq (norm_nonneg _)])

set_option maxHeartbeats 750000 in
set_option linter.style.haveILetI false in
private theorem actual_native_end_tensor_squared_kato :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts; letI := G.ambientManifold
  let E := S.bundle; let H := S.endGeometry; let g := S.metricData.metric; let D := S.nativeEnd;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  let normArray := fun {p : ℕ} (T : Tensor p) (q : P) =>
    ‖CFCMetricReadout.originalTensorReadout F g q ASDWeightedGauge.endCoefficientBasis (T q)‖;
  ∀ (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor F T),
  let N := EndHigherCovariantJets.endFirstTensor E H g D.val T hT;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (normArray T q)^2) ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => (normArray T x)^2) q v‖ ≤
        2 * normArray T q * (normArray N q * Real.sqrt (g.tensor q v v)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H g D
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F Tensor normArray p T hT N
  let V := ASDWeightedGauge.EndFiber E
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  let tan := TangentSpace (𝓡 4) (M := P)
  let Q := fun q : P => (normArray T q)^2
  have atPoint (q : P) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ Q q ∧
      ∀ v : tan q, ‖mvfderiv (𝓡 4) Q q v‖ ≤
        2 * normArray T q * (normArray N q * Real.sqrt (g.tensor q v v)) := by
    let U := (extChartAt (𝓡 4) q).source
    have hU : IsOpen U := isOpen_extChartAt_source q
    have hq : q ∈ U := mem_extChartAt_source q
    let f := LocalMetricFrame.frameField g q
    have hf (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,f i x⟩ : TangentBundle (𝓡 4) P)) U :=
      LocalMetricFrame.frameField_contMDiffOn g q i
    choose Y hY hYf using fun i => original_local_smooth_section_has_global_germ
      (F := Model 4) (V := tan) U hU q hq (f i) (hf i)
    let a (w : Fin p → Fin 4) (x : P) := T x (fun i => Y (w i) x)
    have ha (w : Fin p → Fin 4) : ASDWeightedGauge.SmoothEndSection E H (a w) :=
      contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT
        univ isOpen_univ (fun i => Y (w i)) (fun i => (hY (w i)).contMDiffOn))
    let phys (x : P) := PhysicalTangentMetric.PhysicalTangent.toNative g x
    let B (x : P) (i : Fin 4) := (phys x).symm (f i x)
    have ho (x : P) (hx : x ∈ U) : Orthonormal ℝ (B x) := by
      rw [orthonormal_iff_ite]
      intro i j
      exact LocalMetricFrame.frameField_pair g q x hx i j
    have hsp (x : P) (hx : x ∈ U) : ⊤ ≤ Submodule.span ℝ (Set.range (B x)) := by
      intro w _
      let c (i : Fin 4) := g.tensor x (phys x w) (f i x)
      have hw : w = ∑ i, c i • B x i := by
        have h := congrArg (phys x).symm (LocalMetricFrame.frameField_expansion g q x hx (phys x w))
        simpa only [c,B,map_sum,map_smul,LinearEquiv.symm_apply_apply] using h
      rw [hw]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
    let Z (x : P) (hx : x ∈ U) := OrthonormalBasis.mk (ho x hx) (hsp x hx)
    have hZ (x : P) (hx : x ∈ U) (i : Fin 4) :
        phys x (Z x hx i) = f i x := by
      rw [show Z x hx i = B x i from congrFun (OrthonormalBasis.coe_mk (ho x hx) (hsp x hx)) i]
      exact (phys x).apply_symm_apply _
    have hN : ∀ᶠ x in 𝓝 q, ∀ i : Fin 4, Y i x = f i x :=
      eventually_all.2 hYf
    have hEq : Q =ᶠ[𝓝 q] (fun x => ∑ w : Fin p → Fin 4, ‖a w x‖^2) := by
      filter_upwards [hU.mem_nhds hq,hN] with x hx hF
      change (normArray T x)^2 = _
      rw [CFCMetricReadout.originalTensorReadout_norm_sq F g x _ (Z x hx) (T x)]
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      apply congrArg (fun v : V x => ‖v‖)
      change T x (fun j => phys x (Z x hx (w j))) =
        T x (fun j => Y (w j) x)
      congr 1
      funext j
      exact (hZ x hx (w j)).trans (hF (w j)).symm
    have hA (w : Fin p → Fin 4) :=
      native_end_section_norm_square_derivative S (a w) (ha w)
    have hD (I : Finset (Fin p → Fin 4)) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ w ∈ I, ‖a w x‖^2) := by
      induction I using Finset.induction_on with
      | empty => simpa using (contMDiff_const (c := (0:ℝ)))
      | insert w I hw ih =>
        have heq : (fun x => ∑ v ∈ insert w I, ‖a v x‖^2) =
            (fun x => ‖a w x‖^2) + (fun x => ∑ v ∈ I, ‖a v x‖^2) := by
          funext x
          exact Finset.sum_insert hw
        rw [heq]
        exact (hA w).1.add ih
    refine ⟨(hD Finset.univ).contMDiffAt.congr_of_eventuallyEq hEq,?_⟩
    intro v
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    let DF (i : Fin 4) := CovariantSobolev.leviCivitaFormula g (Y i) X
    let c (i l : Fin 4) := g.tensor q (DF i q) (Y l q)
    have hYq (i : Fin 4) : Y i q = f i q := (show Y i =ᶠ[𝓝 q] f i from hYf i).eq_of_nhds
    have hDF (i : Fin 4) : DF i q = ∑ l, c i l • Y l q := by
      simp only [c,hYq]
      exact LocalMetricFrame.frameField_expansion g q q hq (DF i q)
    have hc (i l : Fin 4) : c i l = -c l i := by
      have hPair : (fun x => g.tensor x (Y i x) (Y l x)) =ᶠ[𝓝 q]
          fun _ => (if i = l then (1:ℝ) else 0) := by
        filter_upwards [hU.mem_nhds hq,hN] with x hx hY
        rw [hY i,hY l]
        exact LocalMetricFrame.frameField_pair g q x hx i l
      have hDiff : mvfderiv (𝓡 4) (fun x => g.tensor x (Y i x) (Y l x)) q v = 0 := by
        simp [mvfderiv,hPair.mfderiv_eq]
      have hh := LeviCivitaKoszul.metric_compatible g q X (Y i) (Y l)
        ((hX q).mdifferentiableAt (by simp)) (((hY i) q).mdifferentiableAt (by simp))
        (((hY l) q).mdifferentiableAt (by simp))
      change mvfderiv (𝓡 4) (fun x => g.tensor x (Y i x) (Y l x)) q (X q) =
        c i l + g.tensor q (Y i q) (DF l q) at hh
      rw [hXq,hDiff,g.symmetric q (Y i q) (DF l q)] at hh
      change 0 = c i l + c l i at hh
      linarith
    let n (w : Fin p → Fin 4) := N q (Fin.cons v (fun i => Y (w i) q))
    have hFirst (w : Fin p → Fin 4) :
        D.val (a w) q v = n w + ∑ i : Fin p, ∑ l : Fin 4,
          c (w i) l • a (Function.update w i l) q := by
      let tail : Fin p → field := fun i => Y (w i)
      let all : Fin (p+1) → field := Fin.cons X tail
      have hAll (i : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun x => (⟨x,all i x⟩ : TangentBundle (𝓡 4) P)) q := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [all,Fin.cons_zero] using (hX q).mdifferentiableAt (by simp)
        · simpa only [all,Fin.cons_succ] using ((hY (w j)) q).mdifferentiableAt (by simp)
      have h := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val T hT q all hAll
      have hEval : (fun i => all i q) = Fin.cons v (fun i => Y (w i) q) := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j <;> simp [all,tail,hXq]
      rw [hEval] at h
      change D.val (a w) q v = n w + _
      have hSplit : D.val (a w) q v -
          (∑ i : Fin p, T q (Function.update (fun j => Y (w j) q) i (DF (w i) q))) = n w := by
        have hUpdate (i : Fin p) :
            (fun j => (Function.update (fun l => Y (w l)) i (DF (w i))) j q) =
              Function.update (fun j => Y (w j) q) i (DF (w i) q) := by
          funext j
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h]
        simp only [DF] at hUpdate
        simpa only [CovariantSobolev.covariantStep,all,tail,a,n,N,Fin.cons_succ,Fin.cons_zero,hXq,
          DF,hUpdate] using h
      rw [sub_eq_iff_eq_add] at hSplit
      rw [hSplit]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hDF]
      change (T q).toMultilinearMap (Function.update _ _ _) = _
      rw [(T q).toMultilinearMap.map_update_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [(T q).toMultilinearMap.map_update_smul]
      apply congrArg (fun t : V q => c (w i) l • t)
      change T q (Function.update (fun j => Y (w j) q) i (Y l q)) =
        T q (fun j => Y (Function.update w i l j) q)
      apply congrArg (T q)
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    have hQderiv : mvfderiv (𝓡 4) Q q v = 2 * ∑ w, inner ℝ (a w q) (n w) := by
      have hEqD : mvfderiv (𝓡 4) Q q v =
          mvfderiv (𝓡 4) (fun x => ∑ w : Fin p → Fin 4, ‖a w x‖^2) q v := by
        unfold mvfderiv
        rw [hEq.mfderiv_eq,hEq.eq_of_nhds]
        rfl
      rw [hEqD,finite_real_sum_mvfderiv _ q v
        (fun w => ((hA w).1 q).mdifferentiableAt (by simp))]
      have hd (w : Fin p → Fin 4) :
          mvfderiv (𝓡 4) (fun x => ‖a w x‖^2) q v =
            2 * inner ℝ (a w q) (D.val (a w) q v) := (hA w).2 q v
      let corr (w : Fin p → Fin 4) := ∑ i : Fin p, ∑ l : Fin 4, c (w i) l *
        inner ℝ (a w q) (a (Function.update w i l) q)
      have hOne (w : Fin p → Fin 4) :
          mvfderiv (𝓡 4) (fun x => ‖a w x‖^2) q v =
            2 * (inner ℝ (a w q) (n w) + corr w) := by
        rw [hd,hFirst,inner_add_right]
        simp [corr,inner_sum,real_inner_smul_right]
      have hzero : (∑ w : Fin p → Fin 4, corr w) = 0 := by
        dsimp only [corr]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => finite_skew_pairing_cancel c hc (fun w => a w q) i
      calc
        _ = ∑ w : Fin p → Fin 4, 2 * (inner ℝ (a w q) (n w) + corr w) :=
          Finset.sum_congr rfl fun w _ => hOne w
        _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,hzero,add_zero]
    have hNorm : Real.sqrt (∑ w : Fin p → Fin 4, ‖a w q‖^2) = normArray T q := by
      rw [← hEq.eq_of_nhds,Real.sqrt_sq (norm_nonneg _)]
    have hBound := native_end_tensor_contraction_norm E H g q p (Z q hq) N v
    have hvq (w : Fin p → Fin 4) :
        N q (Fin.cons v (fun i => PhysicalTangentMetric.PhysicalTangent.toNative g q (Z q hq (w i)))) = n w := by
      unfold n
      congr 1
      congr 1
      funext i
      exact (hZ q hq (w i)).trans (hYq (w i)).symm
    simp only [hvq] at hBound
    rw [hQderiv,norm_mul,show ‖(2 : ℝ)‖ = 2 by norm_num]
    calc
      _ ≤ 2 * (Real.sqrt (∑ w, ‖a w q‖^2) * Real.sqrt (∑ w, ‖n w‖^2)) :=
        mul_le_mul_of_nonneg_left (finite_real_pairing_bound (fun w => a w q) n) (by norm_num)
      _ = (2 * normArray T q) * Real.sqrt (∑ w, ‖n w‖^2) := by rw [hNorm,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by positivity)
  exact ⟨fun q => (atPoint q).1,fun q => (atPoint q).2⟩

set_option linter.style.haveILetI false in
private theorem actual_end_tensor_subtracts_smoothly :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion; let P := ASDGeometry.Complement G;
  letI := G.ambientCharts; letI := G.ambientManifold
  let E := S.bundle; let H := S.endGeometry; let g := S.metricData.metric; let D := S.nativeEnd;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  ∀ (p : ℕ) (T U : Tensor p) (hT : CovariantSobolev.SmoothTensor F T)
    (hU : CovariantSobolev.SmoothTensor F U),
  ∃ hSub : CovariantSobolev.SmoothTensor F (T-U),
    EndHigherCovariantJets.endFirstTensor E H g D.val (T-U) hSub =
      EndHigherCovariantJets.endFirstTensor E H g D.val T hT -
        EndHigherCovariantJets.endFirstTensor E H g D.val U hU := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H g D
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F Tensor p T U hT hU
  have hs : CovariantSobolev.SmoothTensor F (T-U) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
    intro O ho X hX
    have h₁ := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT O ho X hX
    have h₂ := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H U hU O ho X hX
    exact h₁.sub_section h₂
  refine ⟨hs,?_⟩
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  choose X hX hv using fun i => original_global_smooth_vector_field_with_value q (v i)
  have hmd (i : Fin (p+1)) := ((hX i) q).mdifferentiableAt (by simp)
  have h₀ := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val (T-U) hs q X hmd
  have h₁ := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val T hT q X hmd
  have h₂ := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val U hU q X hmd
  simp_rw [hv] at h₀ h₁ h₂
  change EndHigherCovariantJets.endFirstTensor E H g D.val (T-U) hs q v =
    EndHigherCovariantJets.endFirstTensor E H g D.val T hT q v -
      EndHigherCovariantJets.endFirstTensor E H g D.val U hU q v
  rw [← h₀,← h₁,← h₂]
  let f : ASDWeightedGauge.EndSection E := fun x => T x (fun i => X i.succ x)
  let h : ASDWeightedGauge.EndSection E := fun x => U x (fun i => X i.succ x)
  have hf : ASDWeightedGauge.SmoothEndSection E H f :=
    contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT univ
      isOpen_univ (fun i => X i.succ) (fun i => (hX i.succ).contMDiffOn))
  have hh : ASDWeightedGauge.SmoothEndSection E H h :=
    contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H U hU univ
      isOpen_univ (fun i => X i.succ) (fun i => (hX i.succ).contMDiffOn))
  have hdiff := (hf.sub_section hh q).mdifferentiableAt (by simp)
  have hAdd := D.val.isCovariantDerivativeOnUniv.add hdiff
    ((hh q).mdifferentiableAt (by simp)) (Set.mem_univ q)
  have hD : D.val (f-h) q (X 0 q) = D.val f q (X 0 q) - D.val h q (X 0 q) := by
    have hEq : (f-h)+h = f := sub_add_cancel _ _
    rw [hEq] at hAdd
    exact eq_sub_of_add_eq (congrArg (fun a : TangentSpace (𝓡 4) q →L[ℝ]
      ASDWeightedGauge.EndFiber E q => a (X 0 q)) hAdd.symm)
  simp only [CovariantSobolev.covariantStep]
  change D.val (f-h) q (X 0 q) - _ = (D.val f q (X 0 q) - _) - (D.val h q (X 0 q) - _)
  let args (i : Fin p) := fun j => (Function.update (fun l : Fin p => X l.succ)
    i (CovariantSobolev.leviCivitaFormula g (X i.succ) (X 0))) j q
  have hsub (i : Fin p) : (T-U) q (args i) = T q (args i) - U q (args i) := rfl
  change D.val (f-h) q (X 0 q) - (∑ i, (T-U) q (args i)) =
    (D.val f q (X 0 q) - ∑ i, T q (args i)) - (D.val h q (X 0 q) - ∑ i, U q (args i))
  simp only [hsub,Finset.sum_sub_distrib,hD]
  abel

set_option linter.style.haveILetI false in
private theorem actual_native_end_tensor_regional_sobolev :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion; let P := ASDGeometry.Complement G;
  letI := G.ambientCharts; letI := G.ambientManifold
  let E := S.bundle; let H := S.endGeometry; let g := S.metricData.metric; let D := S.nativeEnd;
  let μ := S.measure;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace P := borel P;
  let F := ASDWeightedGauge.EndModel;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  let read := fun {p : ℕ} (T : Tensor p) (q : P) =>
    CFCMetricReadout.originalTensorReadout F g q ASDWeightedGauge.endCoefficientBasis (T q);
  ScalarRegionalEstimate G g μ univ univ →
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ 0 < C ∧
    ∀ (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor F T),
    let N := EndHigherCovariantJets.endFirstTensor E H g D.val T hT;
    MemLp (read T) 2 μ → MemLp (read N) 2 μ →
    eLpNorm (read T) 4 μ ≤ C*(eLpNorm (read T) 2 μ + eLpNorm (read N) 2 μ) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H g D μ
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro F Tensor read hScalar
  obtain ⟨C,hC,hEst⟩ := hScalar
  have hm : max C (1 : ℝ≥0∞) < ⊤ :=
    max_lt_iff.mpr ⟨lt_top_iff_ne_top.mpr hC,by norm_num⟩
  refine ⟨max C 1,hm.ne,lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1) (le_max_right _ _),?_⟩
  intro p T hT N hT2 hN2
  let a (q : P) := ‖read T q‖
  let b (q : P) := ‖read N q‖
  let Q (q : P) := (a q)^2
  have hQ := actual_native_end_tensor_squared_kato S p T hT
  have hA : MemLp a 2 μ := hT2.norm
  have hB : MemLp b 2 μ := hN2.norm
  have hn0 : ∀ q : P, 0 ≤ a q := fun _ => norm_nonneg _
  have hF (n : ℕ) : eLpNorm (fun q => norm_regularization (1/((n:ℝ)+1)) (a q)) 4 μ ≤
      C*(eLpNorm a 2 μ + eLpNorm b 2 μ) := by
    let ε := (1:ℝ)/((n:ℝ)+1)
    let u (q : P) := norm_regularization ε (a q)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨hs,hd⟩ := scalar_regularization_smooth_and_derivative Q hQ.1 a hn0 (fun _ => rfl) ε hε
    have hbnd (q : P) : ‖u q‖ ≤ ‖a q‖ := by
      obtain ⟨hz,hb⟩ := norm_regularization_nonneg_le (le_of_lt hε) (hn0 q)
      simpa [u,Real.norm_of_nonneg hz,Real.norm_of_nonneg (hn0 q)] using hb
    have hm : AEStronglyMeasurable u μ := hs.continuous.aestronglyMeasurable
    have hu : MemLp u 2 μ := hA.of_le hm (Eventually.of_forall hbnd)
    have hDeriv (q : P) (v : TangentSpace (𝓡 4) q) :
        ‖mvfderiv (𝓡 4) u q v‖ ≤ b q * Real.sqrt (g.tensor q v v) :=
      hd q v _ (by positivity) (hQ.2 q v)
    specialize hEst u b
    rw [Measure.restrict_univ] at hEst
    exact (hEst hs.contMDiffOn hu hB (fun q _ => hDeriv q)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (eLpNorm_mono_ae hm (Eventually.of_forall hbnd)) le_rfl) zero_le)
  have h := scalar_regularizations_keep_uniform_four_bound μ a hn0 hA.aestronglyMeasurable _ hF
  rw [eLpNorm_norm _ hT2.aestronglyMeasurable,eLpNorm_norm _ hT2.aestronglyMeasurable,
    eLpNorm_norm _ hN2.aestronglyMeasurable] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)

private def end_model_adjoint :
    ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.EndModel :=
  (starLinearEquiv ℝ (A := ASDAdjoint.EndModel)).toLinearMap.toContinuousLinearMap

private theorem model_unitary_apply_adjoint (F : ASDAdjoint.EndModel)
    (h : ∀ v w : SU2Model, inner ℂ (F v) (F w) = inner ℂ v w) :
    (∀ v, F.adjoint (F v) = v) ∧ (∀ v, F (F.adjoint v) = v) := by
  have hl (v : SU2Model) : F.adjoint (F v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, h]
  have hs : Function.Surjective F :=
    LinearMap.surjective_of_injective (f := F.toLinearMap)
      (Function.LeftInverse.injective hl)
  refine ⟨hl,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hs v
  rw [hl]

private theorem smooth_gauge_inverse_orbifold
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle disk G) {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (u : ASDConfiguration.SmoothGauge E)
    (hu : ASDWeightedGauge.OrbifoldSmoothGauge E atlas u) :
    ASDWeightedGauge.OrbifoldSmoothGauge E atlas (smooth_gauge_inverse E u) := by
  intro s
  let C := atlas.charts s
  obtain ⟨f,hf,hVal,hUnit,hDeck⟩ := hu s
  have hu' (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G ν C.chart) :=
    model_unitary_apply_adjoint (f z) fun v w => (hUnit z hz v w).1
  have hmodel (z : Model 4) : end_model_adjoint (f z) = (f z).adjoint := rfl
  refine ⟨end_model_adjoint ∘ f, end_model_adjoint.contDiff.comp_contDiffOn hf,?_,?_,?_⟩
  · intro z v
    have hz : z.val ∈ ASDGeometry.uniformizingSource G ν C.chart := z.property.1
    let q := ASDAdjoint.coverPoint ν C.chart z
    let v' := C.unitaryFrame z ((u.map q).symm ((C.unitaryFrame z).symm v))
    have hv : f z.val v' = v := by
      rw [hVal z v']
      change C.unitaryFrame z (u.map q ((C.unitaryFrame z).symm
        (C.unitaryFrame z ((u.map q).symm ((C.unitaryFrame z).symm v))))) = v
      rw [LinearIsometryEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
    change (f z.val).adjoint v = v'
    rw [← hv, (hu' z.val hz).1]
  · intro z hz v w
    obtain ⟨_,hRight⟩ := hu' z hz
    change inner ℂ ((f z).adjoint v) ((f z).adjoint w) = _ ∧
      ((f z).adjoint v) 0 * ((f z).adjoint w) 1 -
        ((f z).adjoint v) 1 * ((f z).adjoint w) 0 = _
    obtain ⟨h1,h2⟩ := hUnit z hz ((f z).adjoint v) ((f z).adjoint w)
    rw [hRight,hRight] at h1 h2
    exact ⟨h1.symm,h2.symm⟩
  · intro k z hz v
    obtain ⟨d,hd,hd'⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
    let z' := ASDAdjoint.deckCoordinates ν k z
    have hz' := C.deck_source k z hz
    have hCancel (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell (-k)
        (ASDAdjoint.deckUnitaryAction ν C.ell k w) = w := by
      rw [← hd,← hd',ContinuousLinearEquiv.symm_apply_apply]
    have hCancel' (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell k
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) w) = w := by
      rw [← hd,← hd',ContinuousLinearEquiv.apply_symm_apply]
    let w := ASDAdjoint.deckUnitaryAction ν C.ell k
      ((f z).adjoint (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v))
    have hw : f z' w = v := by
      change f (ASDAdjoint.deckCoordinates ν k z) w = v
      rw [hDeck k z hz w]
      dsimp [w]
      rw [hCancel,(hu' z hz).2,hCancel']
    change (f z').adjoint v = w
    rw [← hw,(hu' z' hz').1]

private def frobenius_star {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] :
    ASDAdjoint.FrobeniusEnd X →L[ℝ] ASDAdjoint.FrobeniusEnd X :=
  (starLinearEquiv ℝ (A := ASDAdjoint.FrobeniusEnd X)).toLinearMap.toContinuousLinearMap

private theorem unitary_conjugation_commutes_with_adjoint
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) :
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.adjoint.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
    (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℂ (e (T.adjoint (e.symm v))) w = inner ℂ v (e (T (e.symm w)))
  nth_rw 1 [show w = e (e.symm w) by simp]
  nth_rw 2 [show v = e (e.symm v) by simp]
  rw [e.inner_map_map,e.inner_map_map,ContinuousLinearMap.adjoint_inner_left]



set_option maxHeartbeats 750000 in
set_option linter.style.haveILetI false in
private theorem original_end_connection_commutes_adjoint :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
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
  let E := S.bundle;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Star := (fun q : P => frobenius_star (X := E.Fiber q));
  let tr := fun a => trivializationAt F V a;
  let BA := fun (a : P) => (tr a).baseSet;
  (∀ (a q : P) (hq : q ∈ BA a) (x : V q),
    (tr a).continuousLinearEquivAt ℝ q hq (Star q x) =
      frobenius_star ((tr a).continuousLinearEquivAt ℝ q hq x)) ∧
  ∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H T →
    ASDWeightedGauge.SmoothEndSection E H (fun q => Star q (T q)) ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q), D.val (fun p => Star p (T p)) q v = Star q (D.val T q v) := by

  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E _g A D H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Star _t _BA
  have hCoord (a q : P) (hq : q ∈ (trivializationAt F V a).baseSet) (x : V q) :
      (trivializationAt F V a).continuousLinearEquivAt ℝ q hq (Star q x) =
        frobenius_star ((trivializationAt F V a).continuousLinearEquivAt ℝ q hq x) := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    let L := (trivializationAt F V a).continuousLinearEquivAt ℝ q hq
    change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (L (Star q x)) =
      (ASDAdjoint.FrobeniusEnd.toEnd SU2Model (L x)).adjoint
    have h₁ := H.frame_conjugation a q hq (Star q x)
    have h₂ := H.frame_conjugation a q hq x
    change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (L (Star q x)) = _ at h₁
    change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (L x) = _ at h₂
    rw [h₁,h₂]
    exact unitary_conjugation_commutes_with_adjoint (H.unitaryFrame a q hq) _
  refine ⟨hCoord,?_⟩
  intro T hT
  have hStar : ASDWeightedGauge.SmoothEndSection E H (fun q => Star q (T q)) := by
    intro a
    let tr := trivializationAt F V a
    have ha : a ∈ tr.baseSet := mem_baseSet_trivializationAt F V a
    apply (tr.contMDiffAt_section_iff ha).mpr
    have h := (tr.contMDiffAt_section_iff ha).mp (hT a)
    apply (frobenius_star (X := SU2Model)).contDiff.contMDiff.contMDiffAt.comp a h
      |>.congr_of_eventuallyEq
    filter_upwards [tr.open_baseSet.mem_nhds ha] with q hq
    have eq (w : V q) : (tr (⟨q,w⟩ : TotalSpace F V)).2 =
        tr.continuousLinearEquivAt ℝ q hq w := by
      exact (tr.continuousLinearEquivAt_apply' (R := ℝ) (⟨q,w⟩ : TotalSpace F V)
        (tr.mem_source.mpr hq)).symm
    have hEq := (hCoord a q hq (T q)).symm
    change frobenius_star (tr.continuousLinearEquivAt ℝ q hq (T q)) =
      tr.continuousLinearEquivAt ℝ q hq (Star q (T q)) at hEq
    change (tr (⟨q,Star q (T q)⟩ : TotalSpace F V)).2 =
      frobenius_star ((tr (⟨q,T q⟩ : TotalSpace F V)).2)
    rw [eq,eq]
    exact hEq.symm
  refine ⟨hStar,?_⟩
  intro q v
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro a b
  obtain ⟨s,hs,hsa⟩ := original_global_smooth_rank_two_section_with_value E q a
  obtain ⟨t,ht,htb⟩ := original_global_smooth_rank_two_section_with_value E q b
  let Tt p := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber p) (T p) (t p)
  let Ts p := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber p) (Star p (T p)) (s p)
  have hTt : ASDAdjoint.SmoothOriginalSection E Tt := (H.inclusion_smooth.comp hT).clm_bundle_apply ht
  have hTs : ASDAdjoint.SmoothOriginalSection E Ts := (H.inclusion_smooth.comp hStar).clm_bundle_apply hs
  have hEq : (fun p => E.Hermitian p (Ts p) (t p)) = fun p => E.Hermitian p (s p) (Tt p) :=
    funext fun p => ContinuousLinearMap.adjoint_inner_left _ _ _
  have h1 := S.reference.property.2.1 Ts t hTs ht q v
  have h2 := S.reference.property.2.1 s Tt hs hTt q v
  rw [hEq] at h1
  have hx := h1.symm.trans h2
  have hd1 := D.property.2 (fun p => Star p (T p)) s hStar hs q v
  have hd2 := D.property.2 T t hT ht q v
  rw [← hsa,← htb]
  change inner ℂ (ASDAdjoint.FrobeniusEnd.toEnd _ (D.val (fun p => Star p (T p)) q v) (s q)) (t q) =
    inner ℂ (s q) (ASDAdjoint.FrobeniusEnd.toEnd _ (D.val T q v) (t q))
  rw [hd1,hd2,inner_sub_left,inner_sub_right]
  change inner ℂ (A Ts q v) (t q) -
      inner ℂ ((ASDAdjoint.FrobeniusEnd.toEnd _ (T q)).adjoint (A s q v)) (t q) =
    inner ℂ (s q) (A Tt q v) -
      inner ℂ (s q) (ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (A t q v))
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (A Ts q v) (t q) + inner ℂ (Ts q) (A t q v) =
      inner ℂ (A s q v) (Tt q) + inner ℂ (s q) (A Tt q v) at hx
  have ht' : inner ℂ (Ts q) (A t q v) =
      inner ℂ (s q) (ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (A t q v)) :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [ht'] at hx
  dsimp [Tt] at hx
  linear_combination hx

set_option linter.style.haveILetI false in
set_option maxHeartbeats 500000 in
private theorem same_four_bilinear_limit
    {P X Y Z : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z)
    (v : ℕ → Lp X 4 μ) (V : Lp X 4 μ) (hv : Tendsto v atTop (𝓝 V))
    (w : ℕ → Lp Y 4 μ) (W : Lp Y 4 μ) (hw : Tendsto w atTop (𝓝 W)) :
    ∃ (z : ℕ → Lp Z 2 μ) (Z0 : Lp Z 2 μ),
      Tendsto z atTop (𝓝 Z0) ∧ ∀ n, (z n : P → Z) =ᵐ[μ] fun q => B (v n q) (w n q) := by
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
    norm_num⟩
  let M (x : Lp X 4 μ) (y : Lp Y 4 μ) : Lp Z 2 μ := B.holder 2 x y
  refine ⟨fun n => M (v n) (w n), M V W,?_,fun n => B.coeFn_holder (r := 2) (v n) (w n)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hv' : Tendsto (fun n => ‖v n-V‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero] using (hv.sub (tendsto_const_nhds (x := V))).norm
  have hw' : Tendsto (fun n => ‖w n-W‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero] using (hw.sub (tendsto_const_nhds (x := W))).norm
  let C : ℝ := ‖B‖
  let b (n : ℕ) := C*‖v n-V‖*‖w n‖+C*‖V‖*‖w n-W‖
  have hb : Tendsto b atTop (𝓝 0) := by
    have hr1 := (hv'.const_mul C).mul hw.norm
    have hr2 := hw'.const_mul (C*‖V‖)
    simpa only [mul_zero,zero_mul,add_zero] using hr1.add hr2
  apply squeeze_zero (fun _ => norm_nonneg _) _ hb
  intro n
  have h1 : M (v n) (w n) = M (v n-V) (w n) + M V (w n) := by
    change B.holder 2 (v n) (w n) = B.holder 2 (v n-V) (w n) + B.holder 2 V (w n)
    rw [← B.holder_add_left,sub_add_cancel]
  have h2 : M V (w n) = M V (w n-W) + M V W := by
    change B.holder 2 V (w n) = B.holder 2 V (w n-W)+B.holder 2 V W
    rw [← B.holder_add_right,sub_add_cancel]
  have hEq : M (v n) (w n)-M V W = M (v n-V) (w n) + M V (w n-W) := by
    rw [h1,h2]
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add
    (B.norm_holder_apply_apply_le (r := 2) (v n-V) (w n))
    (B.norm_holder_apply_apply_le (r := 2) V (w n-W)))

section ProductJetConvergence

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) (r : ℕ)

private abbrev EndReadoutSequence (r : ℕ) (P : Type*) :=
  ℕ → (k : ℕ) → P → CFCBlock r (endRank k)

private def MeasuredEndSlotConvergence (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : EndReadoutSequence r P) (k : ℕ) : Prop :=
  ∃ (v : ℕ → Lp (CFCBlock r (endRank k)) p μ) (V : Lp (CFCBlock r (endRank k)) p μ),
    Tendsto v atTop (𝓝 V) ∧ ∀ n, (v n : P → CFCBlock r (endRank k)) =ᵐ[μ] f n k

private def BoundedEndZeroConvergence (f : EndReadoutSequence r P) (k : ℕ := 0) : Prop :=
  ∃ (C : ℝ) (U : P → CFCBlock r (endRank k)),
    0 ≤ C ∧ AEStronglyMeasurable U μ ∧
    (∀ n, AEStronglyMeasurable (f n k) μ) ∧
    (∀ᵐ q ∂μ, ‖U q‖ ≤ C) ∧
    (∀ n, ∀ᵐ q ∂μ, ‖f n k q‖ ≤ C) ∧
    (∀ᵐ q ∂μ, Tendsto (fun n => f n k q) atTop (𝓝 (U q)))

set_option maxHeartbeats 500000 in
private theorem mixed_order_product_convergence
    (m j : ℕ) (hj : 0 < j) (hjm : j ≤ m) (s : OrderedSplit j)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (f g : EndReadoutSequence r P)
    (hf₀ : BoundedEndZeroConvergence μ r f)
    (hg₀ : BoundedEndZeroConvergence μ r g)
    (hf₂ : ∀ k, 0 < k → k ≤ m → MeasuredEndSlotConvergence μ r 2 f k)
    (hg₂ : ∀ k, 0 < k → k ≤ m → MeasuredEndSlotConvergence μ r 2 g k)
    (hf₄ : ∀ k, 0 < k → k < m → MeasuredEndSlotConvergence μ r 4 f k)
    (hg₄ : ∀ k, 0 < k → k < m → MeasuredEndSlotConvergence μ r 4 g k) :
    ∃ (v : ℕ → Lp (CFCBlock r (endRank j)) 2 μ) (V : Lp (CFCBlock r (endRank j)) 2 μ),
      Tendsto v atTop (𝓝 V) ∧
      ∀ n, (v n : P → CFCBlock r (endRank j)) =ᵐ[μ]
        fun q => end_read_product r B s (f n (OrderedSplit.left s) q)
          (g n (OrderedSplit.right s) q) := by
  let k := OrderedSplit.left s
  let l := OrderedSplit.right s
  let M := end_read_product r B s
  have hkl : k + l = j := end_orders_add s
  have hk : k ≤ m := by omega
  have hl : l ≤ m := by omega
  change ∃ (v : ℕ → Lp (CFCBlock r (endRank j)) 2 μ) (V : Lp (CFCBlock r (endRank j)) 2 μ),
    Tendsto v atTop (𝓝 V) ∧
    ∀ n, (v n : P → CFCBlock r (endRank j)) =ᵐ[μ] fun q => M (f n k q) (g n l q)
  by_cases h0 : k = 0
  · have hzero : BoundedEndZeroConvergence μ r f k := by rw [h0]; exact hf₀
    obtain ⟨C,U,hC,hU,hf,hUB,hfB,hLim⟩ := hzero
    obtain ⟨v,V,hv,hRead⟩ := hg₂ l (by omega) hl
    refine ⟨fun n => bounded_factor_l2 μ M (f n k) (hf n) C hC (hfB n) (v n),
      bounded_factor_l2 μ M U hU C hC hUB V,
      bounded_factor_tendsto μ M (fun n => f n k) U hf hU C hC hfB hUB hLim v V hv,?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M (f n k) (hf n) C hC (hfB n) (v n),hRead n]
      with q hq hq'
    simpa only [hq'] using hq
  by_cases h1 : l = 0
  · have hzero : BoundedEndZeroConvergence μ r g l := by rw [h1]; exact hg₀
    obtain ⟨C,U,hC,hU,hg,hUB,hgB,hLim⟩ := hzero
    obtain ⟨v,V,hv,hRead⟩ := hf₂ k (by omega) hk
    refine ⟨fun n => bounded_factor_l2 μ M.flip (g n l) (hg n) C hC (hgB n) (v n),
      bounded_factor_l2 μ M.flip U hU C hC hUB V,
      bounded_factor_tendsto μ M.flip (fun n => g n l) U hg hU C hC hgB hUB hLim v V hv,?_⟩
    intro n
    filter_upwards [bounded_factor_read μ M.flip (g n l) (hg n) C hC (hgB n) (v n),hRead n]
      with q hq hq'
    simpa only [hq',ContinuousLinearMap.flip_apply] using hq
  · obtain ⟨v,V,hv,hvRead⟩ := hf₄ k (by omega) (by omega)
    obtain ⟨w,W,hw,hwRead⟩ := hg₄ l (by omega) (by omega)
    obtain ⟨z,Z0,hz,hRead⟩ := same_four_bilinear_limit μ M v V hv w W hw
    refine ⟨z,Z0,hz,?_⟩
    intro n
    filter_upwards [hRead n,hvRead n,hwRead n] with q hq hf hg
    exact hq.trans (congrArg₂ (fun x y => M x y) hf hg)

private theorem finite_list_lp_sum_ae {X A : Type*} [NormedAddCommGroup X]
    (s : List A) (f : A → Lp X 2 μ) :
    (fun q => ((s.map f).sum : Lp X 2 μ) q) =ᵐ[μ]
      fun q => (s.map fun a => f a q).sum := by
  induction s with
  | nil =>
    filter_upwards [Lp.coeFn_zero X (2 : ℝ≥0∞) μ] with q hq
    exact hq
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (s.map f).sum,ih] with q hq hq'
    exact hq.trans (congrArg (fun t => f a q + t) hq')

private theorem finite_list_lp_sum_tendsto {X A : Type*} [NormedAddCommGroup X]
    (s : List A) (v : A → ℕ → Lp X 2 μ) (V : A → Lp X 2 μ)
    (h : ∀ a, Tendsto (v a) atTop (𝓝 (V a))) :
    Tendsto (fun n => (s.map fun a => v a n).sum) atTop (𝓝 ((s.map V).sum)) := by
  induction s with
  | nil => simpa only [List.map_nil,List.sum_nil] using tendsto_const_nhds
  | cons a s ih =>
    simpa only [List.map_cons,List.sum_cons] using (h a).add ih

private theorem exact_order_product_convergence
    (m j : ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (B : CFCFiber r →L[ℝ] CFCFiber r →L[ℝ] CFCFiber r)
    (f g : EndReadoutSequence r P)
    (hf₀ : BoundedEndZeroConvergence μ r f)
    (hg₀ : BoundedEndZeroConvergence μ r g)
    (hf₂ : ∀ k, 0 < k → k ≤ m → MeasuredEndSlotConvergence μ r 2 f k)
    (hg₂ : ∀ k, 0 < k → k ≤ m → MeasuredEndSlotConvergence μ r 2 g k)
    (hf₄ : ∀ k, 0 < k → k < m → MeasuredEndSlotConvergence μ r 4 f k)
    (hg₄ : ∀ k, 0 < k → k < m → MeasuredEndSlotConvergence μ r 4 g k) :
    ∃ (v : ℕ → Lp (CFCBlock r (endRank j)) 2 μ) (V : Lp (CFCBlock r (endRank j)) 2 μ),
      Tendsto v atTop (𝓝 V) ∧
      ∀ n, (v n : P → CFCBlock r (endRank j)) =ᵐ[μ] fun q =>
        ((splits j).map fun s => end_read_product r B s
          (f n (OrderedSplit.left s) q) (g n (OrderedSplit.right s) q)).sum := by
  choose v V hv hRead using fun s => mixed_order_product_convergence μ r m j hj hjm s B f g
    hf₀ hg₀ hf₂ hg₂ hf₄ hg₄
  refine ⟨fun n => ((splits j).map fun s => v s n).sum,((splits j).map V).sum,
    finite_list_lp_sum_tendsto μ (splits j) v V hv,?_⟩
  intro n
  have hOn (l : List (OrderedSplit j)) : ∀ᵐ q ∂μ, ∀ s ∈ l, v s n q =
      end_read_product r B s (f n (OrderedSplit.left s) q) (g n (OrderedSplit.right s) q) := by
    induction l with
    | nil => exact Eventually.of_forall (by simp)
    | cons s l ih =>
      filter_upwards [hRead s n,ih] with q hq hAll x hx
      rcases List.mem_cons.mp hx with hxs | hxl
      · subst x; exact hq
      · exact hAll x hxl
  filter_upwards [finite_list_lp_sum_ae μ (splits j) (fun s => v s n),hOn (splits j)] with q hq hAll
  refine hq.trans (congrArg List.sum ?_)
  exact List.map_congr_left hAll

end ProductJetConvergence

set_option maxHeartbeats 450000 in
set_option linter.style.haveILetI false in
private theorem original_gauge_same_slot_l4_lifts :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  let m := S.order;
  let Slot := fun j : Fin m =>
    CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1);
  let lowIdx (j : Fin (m-1)) : Fin m := ⟨j.val,by
    have hj := j.isLt
    omega⟩;
  let nextIdx (j : Fin (m-1)) : Fin m := ⟨j.val+1,by
    have hj := j.isLt
    omega⟩;
  ∃ lift4 : ∀ j : Fin (m-1), S.Gauge → Lp (Slot (lowIdx j)) 4 μ,
    ∀ j : Fin (m-1), ∃ C : ℝ, 0 < C ∧
      (∀ u : S.Gauge, (fun q : P => lift4 j u q) =ᵐ[μ]
        fun q => (u.val.2.ofLp (lowIdx j)) q) ∧
      (∀ u v : S.Gauge, ‖lift4 j u - lift4 j v‖ ≤ C *
        (‖u.val.2.ofLp (lowIdx j) - v.val.2.ofLp (lowIdx j)‖ +
          ‖u.val.2.ofLp (nextIdx j) - v.val.2.ofLp (nextIdx j)‖)) := by

  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V _Tan _TanMap _EndMap hGeom m Slot low next
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let T (u : Core) := ASDWeightedGauge.gaugeTensor E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val)
  let R (u : Core) (k : ℕ) := CovariantSobolev.weightedJet F g D.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (T u) k
  let J (u : Core) (k : ℕ) := EndHigherCovariantJets.smoothEndJetTensor
    E H g A D (T u) u.property.2.1 k
  let read {p : ℕ} (t : CovariantSobolev.Tensor (n := 4) (V := V) p) (q : P) :=
    CFCMetricReadout.originalTensorReadout F g q ASDWeightedGauge.endCoefficientBasis (t q)
  have hRead (u : Core) (k : ℕ) : read (J u k) = R u k := by
    funext q
    apply PiLp.ext
    intro i
    have he := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D
      (T u) u.property.2.1 k q) (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F ASDWeightedGauge.endCoefficientBasis q
        (J u k q (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F ASDWeightedGauge.endCoefficientBasis q
        (CovariantSobolev.jetAt F g D.val (T u) k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2
    rw [he,one_mul]
  have hCompute (u : Core) (k : ℕ) :
      ∀ hJ : CovariantSobolev.SmoothTensor F (J u k),
        EndHigherCovariantJets.endFirstTensor E H g D.val (J u k) hJ = J u (k+1) := by
    intro hJ
    exact (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D (T u) u.property.2.1 k).symm
  have hRaw (u : Core) (j : Fin m) : (fun q => (σ u).ofLp j q) =ᵐ[μ] R u (j.val+1) :=
    (u.property.2.2 j).coeFn_toLp
  have hScalar := same_original_scalar_regional_windows_glue S hGeom
    (original_scalar_compact_chart_estimate S hGeom)
  obtain ⟨C,hC,hCpos,hSob⟩ := actual_native_end_tensor_regional_sobolev S hScalar
  let Γ := S.Gauge
  have hApprox (x : Γ) := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ A D m x
  choose approx hApproximates using hApprox
  have hSlot (x : Γ) (j : Fin m) :
      Tendsto (fun n => (σ (approx x n)).ofLp j) atTop (𝓝 (x.val.2.ofLp j)) := by
    have hPos : Tendsto (fun n => σ (approx x n)) atTop (𝓝 x.val.2) :=
      (continuous_snd.tendsto x.val).comp (hApproximates x)
    exact ((PiLp.continuous_apply 2 _ j).tendsto x.val.2).comp hPos
  have hLifts (j : Fin (m-1)) :
      ∃ lift : Γ → Lp (Slot (low j)) 4 μ,
      (∀ u : Γ, (fun q => lift u q) =ᵐ[μ] fun q => (u.val.2.ofLp (low j)) q) ∧
      ∀ u v : Γ, ‖lift u - lift v‖ ≤ C.toReal *
        (‖u.val.2.ofLp (low j) - v.val.2.ofLp (low j)‖ +
          ‖u.val.2.ofLp (next j) - v.val.2.ofLp (next j)‖) := by
    let k := (low j).val+1
    have hk : (next j).val+1 = k+1 := rfl
    let d := endRank k
    have hSmooth (u : Core) : CovariantSobolev.SmoothTensor F (J u k) :=
      EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D (T u) u.property.2.1 k
    have hLow₂ (u : Core) : MemLp (R u k) 2 μ := u.property.2.2 (low j)
    have hHigh₂ (u : Core) : MemLp (R u (k+1)) 2 μ := by
      rw [← hk]
      exact u.property.2.2 (next j)
    let first (u : Core) := EndHigherCovariantJets.endFirstTensor E H g D.val (J u k) (hSmooth u)
    have hFirstRead (u : Core) : read (first u) = R u (k+1) :=
      (congrArg (fun t : CovariantSobolev.Tensor (n := 4) (V := V) (d+1) => read t)
        (hCompute u k (hSmooth u))).trans (hRead u (k+1))
    have hFour (u : Core) : MemLp (R u k) 4 μ := by
      have h := hSob d (J u k) (hSmooth u)
      change MemLp (read (J u k)) 2 μ → MemLp (read (first u)) 2 μ →
        eLpNorm (read (J u k)) 4 μ ≤ C * (eLpNorm (read (J u k)) 2 μ +
          eLpNorm (read (first u)) 2 μ) at h
      rw [hRead u k,hFirstRead u] at h
      exact (h (hLow₂ u) (hHigh₂ u)).trans_lt (lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
          ⟨(hLow₂ u).eLpNorm_ne_top,(hHigh₂ u).eLpNorm_ne_top⟩)))
    let w (u : Core) : Lp (Slot (low j)) 4 μ := (hFour u).toLp (R u k)
    have hAlle (u : Core) : (fun q => w u q) =ᵐ[μ] fun q => (σ u).ofLp (low j) q :=
      (hFour u).coeFn_toLp.trans (hRaw u (low j)).symm
    have hBnd (u v : Core) :
        ‖w u-w v‖ ≤ C.toReal *
          (‖(σ u).ofLp (low j)-(σ v).ofLp (low j)‖ +
            ‖(σ u).ofLp (next j)-(σ v).ofLp (next j)‖) := by
      let L (u : Core) := (σ u).ofLp (low j)
      let N (u : Core) := (σ u).ofLp (next j)
      obtain ⟨hSm,hFirst⟩ := actual_end_tensor_subtracts_smoothly S d
        (J u k) (J v k) (hSmooth u) (hSmooth v)
      let diff := J u k - J v k
      let diffFirst := EndHigherCovariantJets.endFirstTensor E H g D.val diff hSm
      have hLin {p : ℕ} (a b : CovariantSobolev.Tensor (n := 4) (V := V) p) :
          read (a-b) = read a - read b := by
        funext q
        let A := CFCMetricReadout.originalTensorReadout (V := V) (p := p) F g q
          ASDWeightedGauge.endCoefficientBasis
        change A (a q-b q) = A (a q)-A (b q)
        exact map_sub A (a q) (b q)
      have hLoR : read diff = R u k-R v k :=
        (hLin (J u k) (J v k)).trans (congrArg₂ (·-·) (hRead u k) (hRead v k))
      have hHiR : read diffFirst = R u (k+1)-R v (k+1) := by
        calc
          _ = read (first u - first v) :=
            congrArg (fun t : CovariantSobolev.Tensor (n := 4) (V := V) (d+1) => read t) hFirst
          _ = _ := (hLin (first u) (first v)).trans
            (congrArg₂ (·-·) (hFirstRead u) (hFirstRead v))
      have hs := hSob d diff hSm
      change MemLp (read diff) 2 μ → MemLp (read diffFirst) 2 μ →
        eLpNorm (read diff) 4 μ ≤ C * (eLpNorm (read diff) 2 μ +
          eLpNorm (read diffFirst) 2 μ) at hs
      rw [hLoR,hHiR] at hs
      have h := hs ((hLow₂ u).sub (hLow₂ v)) ((hHigh₂ u).sub (hHigh₂ v))
      have hLo : (fun q => (L u - L v) q) =ᵐ[μ] R u k - R v k := by
        filter_upwards [Lp.coeFn_sub (L u) (L v),hRaw u (low j),hRaw v (low j)] with q ha hb hc
        exact ha.trans (congrArg₂ (·-·) hb hc)
      have hHi : (fun q => (N u - N v) q) =ᵐ[μ] R u (k+1) - R v (k+1) := by
        filter_upwards [Lp.coeFn_sub (N u) (N v),hRaw u (next j),hRaw v (next j)] with q ha hb hc
        exact ha.trans (congrArg₂ (·-·) hb hc)
      have hW : (fun q => (w u-w v) q) =ᵐ[μ] R u k - R v k := by
        filter_upwards [Lp.coeFn_sub (w u) (w v),(hFour u).coeFn_toLp,(hFour v).coeFn_toLp]
          with q ha hb hc
        exact ha.trans (congrArg₂ (·-·) hb hc)
      rw [← eLpNorm_congr_ae hW,← eLpNorm_congr_ae hLo,← eLpNorm_congr_ae hHi] at h
      have hLn := (Lp.memLp (L u-L v)).eLpNorm_ne_top
      have hNn := (Lp.memLp (N u-N v)).eLpNorm_ne_top
      have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
        (ENNReal.add_ne_top.mpr ⟨hLn,hNn⟩)) h
      rw [ENNReal.toReal_mul,ENNReal.toReal_add hLn hNn,← Lp.norm_def,← Lp.norm_def,← Lp.norm_def] at hR
      exact hR
    exact lip_extension_of_same_l2_slots μ approx (fun u => (σ u).ofLp (low j))
      (fun u => (σ u).ofLp (next j)) (fun x => x.val.2.ofLp (low j))
      (fun x => x.val.2.ofLp (next j)) (fun x => hSlot x (low j)) (fun x => hSlot x (next j))
      w C.toReal (ENNReal.toReal_pos hCpos.ne' hC) hAlle hBnd
  choose lift hLift using hLifts
  exact ⟨lift,fun j => ⟨C.toReal,ENNReal.toReal_pos hCpos.ne' hC,(hLift j).1,(hLift j).2⟩⟩

set_option maxHeartbeats 450000 in
private def end_star_slots (r p : ℕ) (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) :
    CFCBlock r p →L[ℝ] CFCBlock r p := by
  let C := cfc_model_equiv b
  let star := C.toContinuousLinearMap.comp
    ((frobenius_star (X := SU2Model)).comp C.symm.toContinuousLinearMap)
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : CFCWord p × Fin r =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i.2).comp
        (star.comp (end_block_slot r p i.1)))

set_option linter.style.haveILetI false in
private theorem original_smooth_end_tensor_star :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion; let P := ASDGeometry.Complement G;
  letI := G.ambientCharts; letI := G.ambientManifold
  let E := S.bundle; let H := S.endGeometry; let g := S.metricData.metric;
  let A := S.reference.val.val; let D := S.nativeEnd;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let Star := fun {p : ℕ} (T : Tensor p) (q : P) =>
    (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (T q);
  ∀ (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor F T),
  ∃ hStar : CovariantSobolev.SmoothTensor F (Star T),
    ∀ (j : ℕ) (q : P),
      CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis
        (fun _ => 1) (Star T) j q =
      end_star_slots ASDWeightedGauge.endCoefficientDimension (CovariantSobolev.tensorRank p j)
        ASDWeightedGauge.endCoefficientBasis
        (CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T j q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H g A D
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tensor Star p T hT
  let L (q : P) := frobenius_star (X := E.Fiber q)
  obtain ⟨hCoord,hSection⟩ := original_end_connection_commutes_adjoint S
  have hSmooth {k : ℕ} (U : Tensor k) (hU : CovariantSobolev.SmoothTensor F U) :
      CovariantSobolev.SmoothTensor F (Star U) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
    intro O hO X hX q hq
    let a : ASDWeightedGauge.EndSection E := fun x => U x (fun i => X i x)
    have ha := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H U hU O hO X hX
    obtain ⟨σ,hσ,hg⟩ := original_local_smooth_section_has_global_germ (F := F) (V := V)
      O hO q hq a ha
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hSection σ hσ).1 q).congr_of_eventuallyEq
    filter_upwards [hg] with x hx
    change (⟨x,L x (a x)⟩ : TotalSpace F V) = ⟨x,L x (σ x)⟩
    rw [hx]
  have hFirst {k : ℕ} (U : Tensor k) (hU : CovariantSobolev.SmoothTensor F U)
      (hU' : CovariantSobolev.SmoothTensor F (Star U)) :
      EndHigherCovariantJets.endFirstTensor E H g D.val (Star U) hU' =
        Star (EndHigherCovariantJets.endFirstTensor E H g D.val U hU) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
    have hm (i : Fin (k+1)) := ((hX i) q).mdifferentiableAt (by simp)
    have hn := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val U hU q X hm
    have hn' := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val (Star U) hU' q X hm
    simp_rw [hXq] at hn hn'
    let a : ASDWeightedGauge.EndSection E := fun x => U x (fun i => X i.succ x)
    have ha : ASDWeightedGauge.SmoothEndSection E H a :=
      contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H U hU univ
        isOpen_univ (fun i => X i.succ) (fun i => (hX i.succ).contMDiffOn))
    change _ = L q (EndHigherCovariantJets.endFirstTensor E H g D.val U hU q v)
    rw [← hn',← hn]
    have hc := (hSection a ha).2 q (X 0 q)
    change D.val (fun x => L x (a x)) q (X 0 q) - _ =
      L q (D.val a q (X 0 q) - _)
    rw [hc,map_sub,map_sum]
    rfl
  let hT' := hSmooth T hT
  refine ⟨hT',?_⟩
  let J (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT j
  let J' (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D (Star T) hT' j
  have hJ (j : ℕ) : J' j = Star (J j) := by
    induction j with
    | zero => rfl
    | succ j hj =>
      change EndHigherCovariantJets.smoothEndJetTensor E H g A D (Star T) hT' (j+1) =
        Star (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT (j+1))
      rw [EndHigherCovariantJets.smoothEndJetTensor_succ,EndHigherCovariantJets.smoothEndJetTensor_succ]
      let k := CovariantSobolev.tensorRank p j
      let SmoothTensor := {U : Tensor k // CovariantSobolev.SmoothTensor F U}
      let step (U : SmoothTensor) := EndHigherCovariantJets.endFirstTensor E H g D.val U.val U.property
      let U : SmoothTensor := ⟨J' j,EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D (Star T) hT' j⟩
      let U' : SmoothTensor := ⟨Star (J j),hSmooth _ (EndHigherCovariantJets.smoothEndJetTensor_smooth
        E H g A D T hT j)⟩
      have he : U = U' := Subtype.ext hj
      exact (congrArg step he).trans (hFirst (J j)
        (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT j) U'.property)
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let C := cfc_model_equiv b
  intro j q
  let coord := CovariantSobolev.fiberCoordinates F (V := V) q
  have hGram : CovariantSobolev.fiberGram F (V := V) b q = Matrix.gram ℝ b := by
    ext i k
    change inner ℝ (coord.symm (b i)) (coord.symm (b k)) = inner ℝ (b i) (b k)
    have h := EndTensorBorelReadout.trivialization_inner E H q q
      (mem_baseSet_trivializationAt F V q) (coord.symm (b i)) (coord.symm (b k))
    change inner ℝ (coord (coord.symm (b i))) (coord (coord.symm (b k))) = _ at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm
  have hRead (z : V q) : CFCMetricReadout.originalFiberIsometry F (V := V) q b z = C (coord z) := by
    apply PiLp.ext
    intro i
    change (∑ k, CFC.sqrt (CovariantSobolev.fiberGram F (V := V) b q) i k *
      b.repr (coord z) k) = _
    rw [hGram]
    rfl
  let ζ (w : CFCWord (CovariantSobolev.tensorRank p j)) :=
    fun i => CovariantSobolev.metricFrame g q (w i)
  let R (U : Tensor p) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) U j q
  have hR (w : CFCWord (CovariantSobolev.tensorRank p j)) :
      end_block_slot r (CovariantSobolev.tensorRank p j) w (R T) =
        C (coord (J j q (ζ w))) := by
    rw [← hRead]
    apply PiLp.ext
    intro i
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rw [EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT j q]
    rfl
  apply PiLp.ext
  intro i
  change (R (Star T)).ofLp i = (end_star_slots r _ b (R T)).ofLp i
  have hLeft : (R (Star T)).ofLp i =
      (CFCMetricReadout.originalFiberIsometry F (V := V) q b
        (CovariantSobolev.jetAt F g D.val (Star T) j q (ζ i.1))).ofLp i.2 := by
    simp only [R,CovariantSobolev.weightedJet,one_mul]
    rfl
  rw [hLeft]
  change _ = (C (frobenius_star (C.symm (end_block_slot r _ i.1 (R T))))).ofLp i.2
  have hfull : J' j q (ζ i.1) = CovariantSobolev.jetAt F g D.val (Star T) j q (ζ i.1) :=
    congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D (Star T) hT' j q) (ζ i.1)
  rw [← hfull,hJ j,hR,hRead,C.symm_apply_apply]
  exact congrArg (fun x => (C x).ofLp i.2)
    (hCoord q q (mem_baseSet_trivializationAt F V q) (J j q (ζ i.1)))

set_option maxHeartbeats 450000 in
set_option linter.style.haveILetI false in
private theorem actual_gauge_inverse_in_same_closure :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion; let P := ASDGeometry.Complement G;
  letI := G.ambientCharts; letI := G.ambientManifold
  let E := S.bundle; let H := S.endGeometry; let g := S.metricData.metric;
  let A := S.reference.val.val; let D := S.nativeEnd; let μ := S.measure; let m := S.order;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace P := borel P;
  ∀ x : S.Gauge, ∃ y : S.Gauge, y.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E x.val.1 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E H g A D μ m
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  intro x
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
  let i := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let C (j : Fin m) := end_star_slots r (endRank (j.val+1)) b
  let T (u : ASDConfiguration.SmoothGauge E) :=
    ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u)
  let R (u : ASDConfiguration.SmoothGauge E) (k : ℕ) :=
    CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (T u) k
  have hInverse (u : ASDConfiguration.SmoothGauge E) :
      T (smooth_gauge_inverse E u) = fun q =>
        (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (T u q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
    change (u.map q).symm.toContinuousLinearMap = (u.map q).toContinuousLinearMap.adjoint
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro a b
    change inner ℂ ((u.map q).symm a) b = inner ℂ a (u.map q b)
    have h := u.hermitian q ((u.map q).symm a) b
    change inner ℂ ((u.map q) ((u.map q).symm a)) ((u.map q) b) =
      inner ℂ ((u.map q).symm a) b at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hLift (u : Core) :
      CovariantSobolev.SmoothTensor F (T (smooth_gauge_inverse E u.val)) ∧
        ∀ j : Fin m, R (smooth_gauge_inverse E u.val) (j.val+1) = C j ∘ R u.val (j.val+1) := by
    obtain ⟨hStar,hRead⟩ := original_smooth_end_tensor_star S 0 (T u.val) u.property.2.1
    refine ⟨?_,?_⟩
    · rw [hInverse]
      exact hStar
    · intro j
      funext q
      exact (congrArg (fun X => CovariantSobolev.weightedJet F g D.val b (fun _ => 1) X (j.val+1) q)
        (hInverse u.val)).trans (hRead (j.val+1) q)
  let w (u : Core) : Core := ⟨smooth_gauge_inverse E u.val,
    smooth_gauge_inverse_orbifold E S.atlas u.val u.property.1,(hLift u).1,
    fun j => by
      change MemLp (R (smooth_gauge_inverse E u.val) (j.val+1)) 2 μ
      rw [(hLift u).2 j]
      exact (C j).comp_memLp' (u.property.2.2 j)⟩
  have hJet (u : Core) (j : Fin m) : (σ (w u)).ofLp j = (C j).compLp ((σ u).ofLp j) := by
    apply Lp.ext
    filter_upwards [((w u).property.2.2 j).coeFn_toLp, (u.property.2.2 j).coeFn_toLp,
      (C j).coeFn_compLp ((σ u).ofLp j)] with q hW hU hC
    change ((σ (w u)).ofLp j) q = R (smooth_gauge_inverse E u.val) (j.val+1) q at hW
    change ((σ u).ofLp j) q = R u.val (j.val+1) q at hU
    rw [hW,hC,hU,(hLift u).2 j]
    rfl
  obtain ⟨u,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ A D m x
  let inv := ASDWeightedGauge.ContinuousGauge.inverse E x.val.1
  let L := WithLp.toLp 2 (fun j => (C j).compLp (x.val.2.ofLp j))
  have hxPoint : Tendsto (fun n => (i (u n)).1) atTop (𝓝 x.val.1) :=
    (continuous_fst.tendsto x.val).comp hu
  have hxSlot : Tendsto (fun n => σ (u n)) atTop (𝓝 x.val.2) :=
    (continuous_snd.tendsto x.val).comp hu
  have hpoint : Tendsto (fun n => (i (w (u n))).1) atTop (𝓝 inv) :=
    ((gauge_point_inverse_continuous E).tendsto x.val.1).comp hxPoint
  have hpositive : Tendsto (fun n => σ (w (u n))) atTop (𝓝 L) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n => (σ (w (u n))).ofLp j) atTop
      (𝓝 ((C j).compLp (x.val.2.ofLp j)))
    have hMap : Tendsto (fun n => (C j).compLp ((σ (u n)).ofLp j)) atTop
        (𝓝 ((C j).compLp (x.val.2.ofLp j))) :=
      (((C j).compLpL 2 μ).continuous.tendsto (x.val.2.ofLp j)).comp
        (((PiLp.continuous_apply 2 _ j).tendsto (x.val.2)).comp hxSlot)
    exact hMap.congr' (Eventually.of_forall fun n => (hJet (u n) j).symm)
  have hFull : Tendsto (fun n => i (w (u n))) atTop (𝓝 (inv,L)) :=
    hpoint.prodMk_nhds hpositive
  exact ⟨⟨(inv,L),isClosed_closure.mem_of_tendsto hFull
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (w (u n))))⟩,rfl⟩

set_option maxHeartbeats 450000 in
set_option linter.style.haveILetI false in
private theorem actual_same_core_has_native_slot_limits :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m;
  let Slot := fun j : Fin m =>
    CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1);
  let lowIdx (j : Fin (m-1)) : Fin m := ⟨j.val,by
    have hj := j.isLt
    omega⟩;
  let nextIdx (j : Fin (m-1)) : Fin m := ⟨j.val+1,by
    have hj := j.isLt
    omega⟩;
  ∀ (lift4 : ∀ j : Fin (m-1), S.Gauge → Lp (Slot (lowIdx j)) 4 μ),
    (∀ j : Fin (m-1), ∃ C : ℝ, 0 < C ∧
      (∀ u : S.Gauge, (fun q : P => lift4 j u q) =ᵐ[μ]
        fun q : P => u.val.2.ofLp (lowIdx j) q) ∧
      (∀ u v : S.Gauge, ‖lift4 j u - lift4 j v‖ ≤ C *
        (‖u.val.2.ofLp (lowIdx j) - v.val.2.ofLp (lowIdx j)‖ +
          ‖u.val.2.ofLp (nextIdx j) - v.val.2.ofLp (nextIdx j)‖))) →
    ∀ (z : S.Gauge) (u : ℕ → Core),
      Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m (u n))
        atTop (𝓝 z.val) →
      let f : EndReadoutSequence r P := fun n j => CovariantSobolev.weightedJet F g D.val b
        (fun _ => 1) (ASDWeightedGauge.gaugeTensor E
          (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val)) j;
      BoundedEndZeroConvergence μ r f ∧
      (∀ k, 0 < k → k ≤ m → MeasuredEndSlotConvergence μ r 2 f k) ∧
      (∀ k, 0 < k → k < m → MeasuredEndSlotConvergence μ r 4 f k) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F W _Tan TanMap EndMap hTan hEnd m r b Core _J _low _next
  intro lift4 h4 z u hu _f
  let J (k : ℕ) := CFCBlock r (endRank k)
  let Gc := ASDWeightedGauge.ContinuousGauge E
  let Γ := ASDWeightedGauge.Gauge E H S.atlas g μ A D m
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
  let i (a : Core) : Γ := ⟨iCore a,subset_closure (Set.mem_range_self a)⟩
  let R (a : Gc) (k : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
    (ASDWeightedGauge.gaugeTensor E a) k
  let RA (a : Core) := R (ASDWeightedGauge.ContinuousGauge.ofSmooth E a.val)
  have hRaw (a : Core) (j : Fin m) :
      (fun q => (σ a).ofLp j q) =ᵐ[μ] RA a (j.val+1) := (a.property.2.2 j).coeFn_toLp
  let f : EndReadoutSequence r P := fun n => RA (u n)
  have hPos : Tendsto (fun n => σ (u n)) atTop (𝓝 z.val.2) :=
    (continuous_snd.tendsto z.val).comp hu
  have hslot (j : Fin m) : Tendsto (fun n => (σ (u n)).ofLp j) atTop (𝓝 (z.val.2.ofLp j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto (z.val.2)).comp hPos
  refine ⟨?_,?_,?_⟩
  · let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := W) q b
    let W0 (q : P) (v : W q) : J 0 := WithLp.toLp 2 (fun a => CF q v a.2)
    have hRead0 (a : Gc) (q : P) :
        R a 0 q = W0 q (show W q from (a.map q).toContinuousLinearMap) := by
      apply PiLp.ext
      intro l
      simp only [R,CovariantSobolev.weightedJet,one_mul]
      rfl
    have hCont (q : P) : Continuous (W0 q) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun a => (PiLp.continuous_apply 2 _ a.2).comp (CF q).continuous)
    have hNorm (q : P) (v : W q) : ‖W0 q v‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [show ‖v‖ = ‖CF q v‖ by rw [(CF q).norm_map],
        EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
      simp [W0,Fintype.sum_prod_type,endRank,CovariantSobolev.tensorRank] <;> rfl
    have hb (a : Gc) (q : P) : ‖R a 0 q‖ ≤ 1 := by
      rw [hRead0,hNorm,GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H a q]
    have hMeas (n : ℕ) : AEStronglyMeasurable (f n 0) μ :=
      (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots S hTan hEnd
        _ (u n).property.2.1 0).aestronglyMeasurable
    have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => f n 0 q) atTop (𝓝 (R z.val.1 0 q)) := by
      apply Eventually.of_forall
      intro q
      simp_rw [show ∀ n, f n 0 q = RA (u n) 0 q from fun _ => rfl,RA,hRead0]
      exact ((hCont q).tendsto _).comp
        (GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ A D m z u hu q)
    exact ⟨1,R z.val.1 0,zero_le_one,aestronglyMeasurable_of_tendsto_ae atTop hMeas hLim,
      hMeas,Eventually.of_forall (hb z.val.1),
      fun n => Eventually.of_forall (hb (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n).val)),
      hLim⟩
  · intro k hk hkm
    let j : Fin m := ⟨k-1,by omega⟩
    have hj : j.val+1 = k := by dsimp [j]; omega
    rw [← hj]
    exact ⟨fun n => (σ (u n)).ofLp j,z.val.2.ofLp j,hslot j,fun n => hRaw (u n) j⟩
  · intro k hk hkm
    let j : Fin (m-1) := ⟨k-1,by omega⟩
    have hj : (_low j).val+1 = k := by dsimp [_low,j]; omega
    obtain ⟨C,hC,hRead,hLip⟩ := h4 j
    have hLim : Tendsto (fun n => lift4 j (i (u n))) atTop (𝓝 (lift4 j z)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have h0 := ((hslot (_low j)).sub (tendsto_const_nhds (x := z.val.2.ofLp (_low j)))).norm
      have h1 := ((hslot (_next j)).sub (tendsto_const_nhds (x := z.val.2.ofLp (_next j)))).norm
      simp only [sub_self,norm_zero] at h0 h1
      have hC0 := (h0.add h1).const_mul C
      simp only [add_zero,mul_zero] at hC0
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hLip (i (u n)) z) hC0
    rw [← hj]
    exact ⟨fun n => lift4 j (i (u n)),lift4 j z,hLim,fun n =>
      (hRead (i (u n))).trans (hRaw (u n) (_low j))⟩

set_option maxHeartbeats 950000 in
set_option linter.style.haveILetI false in
private theorem actual_gauge_compose_in_same_closure :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Slot := fun j : Fin m =>
    CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1);
  let lowIdx (j : Fin (m-1)) : Fin m := ⟨j.val,by
    have hj := j.isLt
    omega⟩;
  let nextIdx (j : Fin (m-1)) : Fin m := ⟨j.val+1,by
    have hj := j.isLt
    omega⟩;
  ∀ (lift4 : ∀ j : Fin (m-1), S.Gauge → Lp (Slot (lowIdx j)) 4 μ),
    (∀ j : Fin (m-1), ∃ C : ℝ, 0 < C ∧
      (∀ u : S.Gauge, (fun q : P => lift4 j u q) =ᵐ[μ]
        fun q : P => u.val.2.ofLp (lowIdx j) q) ∧
      (∀ u v : S.Gauge, ‖lift4 j u - lift4 j v‖ ≤ C *
        (‖u.val.2.ofLp (lowIdx j) - v.val.2.ofLp (lowIdx j)‖ +
          ‖u.val.2.ofLp (nextIdx j) - v.val.2.ofLp (nextIdx j)‖))) →
    ∀ x y : S.Gauge, ∃ z : S.Gauge, z.val.1 =
      ASDWeightedGauge.ContinuousGauge.compose E x.val.1 y.val.1 := by

  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F W _Tan TanMap EndMap hTan hEnd m _J _low _next lift4 h4 x y
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let J (k : ℕ) := CFCBlock r (endRank k)
  let Gc := ASDWeightedGauge.ContinuousGauge E
  let Γ := ASDWeightedGauge.Gauge E H S.atlas g μ A D m
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m
  let σ := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m
  let iCore := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m
  let i (a : Core) : Γ := ⟨iCore a,subset_closure (Set.mem_range_self a)⟩
  let R (a : Gc) (k : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
    (ASDWeightedGauge.gaugeTensor E a) k
  let RA (a : Core) := R (ASDWeightedGauge.ContinuousGauge.ofSmooth E a.val)
  have hRaw (a : Core) (j : Fin m) :
      (fun q => (σ a).ofLp j q) =ᵐ[μ] RA a (j.val+1) := (a.property.2.2 j).coeFn_toLp
  obtain ⟨u,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ A D m x
  obtain ⟨v,hv⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ A D m y
  obtain ⟨hu0,hu2,hu4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 x u hu
  obtain ⟨hv0,hv2,hv4⟩ := actual_same_core_has_native_slot_limits S hTan hEnd lift4 h4 y v hv
  let w (n : ℕ) := smooth_gauge_product E (u n).val (v n).val
  let B := endModelProduct r b
  let M (j : Fin m) := exact_order_product_convergence μ r m (j.val+1)
    (by omega) (by have := j.isLt; omega) B (fun n => RA (u n)) (fun n => RA (v n))
    hu0 hv0 hu2 hv2 hu4 hv4
  choose V L hV hVL using M
  have hprod n := smooth_gauge_product_has_actual_ordered_slots S (u n).val (v n).val
    (u n).property.2.1 (v n).property.2.1
  have hrepl (j : Fin m) (n : ℕ) :
      (V j n : P → J (j.val+1)) =ᵐ[μ]
        R (ASDWeightedGauge.ContinuousGauge.ofSmooth E (w n)) (j.val+1) :=
    (hVL j n).trans (Eventually.of_forall (fun q => ((hprod n).2 (j.val+1) q).symm))
  let c (n : ℕ) : Core := ⟨w n,
    smooth_gauge_product_orbifold E S.atlas (u n).val (v n).val
      (u n).property.1 (v n).property.1,
    (hprod n).1,fun j => (Lp.memLp (V j n)).ae_eq (hrepl j n)⟩
  have hslot (n : ℕ) (j : Fin m) : (σ (c n)).ofLp j = V j n :=
    Lp.ext ((hRaw (c n) j).trans (hrepl j n).symm)
  have hpos : Tendsto (fun n => σ (c n)) atTop (𝓝 (WithLp.toLp 2 L)) := by
    have h := (PiLp.continuous_toLp 2 _ |>.tendsto L).comp
      (tendsto_pi_nhds.mpr (fun j => hV j))
    convert h using 1
    funext n
    apply PiLp.ext
    exact hslot n
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : ChartedSpace (P × SU2Model) (ASDWeightedGauge.OriginalTotal E) := FiberBundle.chartedSpace'
  letI : LocallyCompactSpace (ASDWeightedGauge.OriginalTotal E) :=
    ChartedSpace.locallyCompactSpace (P × SU2Model) (ASDWeightedGauge.OriginalTotal E)
  let prod := ASDWeightedGauge.ContinuousGauge.compose E x.val.1 y.val.1
  have hx : Tendsto (fun n => (iCore (u n)).1) atTop (𝓝 x.val.1) :=
    (continuous_fst.tendsto x.val).comp hu
  have hy : Tendsto (fun n => (iCore (v n)).1) atTop (𝓝 y.val.1) :=
    (continuous_fst.tendsto y.val).comp hv
  have hpoint : Tendsto (fun n => (iCore (c n)).1) atTop (𝓝 prod) :=
    ((gauge_point_product_continuous E).tendsto (x.val.1,y.val.1)).comp
      (hx.prodMk_nhds hy)
  have hfull : Tendsto (iCore ∘ c) atTop (𝓝 (prod,WithLp.toLp 2 L)) :=
    hpoint.prodMk_nhds hpos
  exact ⟨⟨(prod,WithLp.toLp 2 L),isClosed_closure.mem_of_tendsto hfull
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (c n)))⟩,rfl⟩

open KnotHolonomy.Dots.Development.GaugeGeometry
open private originalScalarWeakRead_uniqueOnItsChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalActualTangentChartBasis originalActualTangentChartBasis_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private weakNativePairingRhs weakDecomposePairingRhs from
  KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits

set_option linter.style.haveILetI false in
private def NativeEndChartReadEq :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  ∀ (a : P) {p : ℕ}, Tensor p → Tensor p → Prop := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro _F _V _Tensor
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let D := S.nativeEnd
  let m := S.order
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
  let cf {p : ℕ} (a : Tensor p) (q : P) (β : Fin p → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b a q β l
  let readEq (a : P) {p : ℕ} (U W : Tensor p) :=
    ∀ (β : Fin p → Fin 4) (l : Fin r), ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ O a → cf U a β l z = cf W a β l z
  let Weak (p : ℕ) (U : Tensor p) (W : Tensor (p+1)) :=
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b U W
  exact readEq

set_option linter.style.haveILetI false in
private theorem native_end_weak_step_unique :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let Weak := fun (p : ℕ) (a : Tensor p) (b : Tensor (p+1)) =>
     CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
      ASDWeightedGauge.endCoefficientBasis a b;
  ∀ {p : ℕ} (a : P) (A B : Tensor p) (U W : Tensor (p+1)),
    Weak p A U → Weak p B W → NativeEndChartReadEq S a A B → NativeEndChartReadEq S a U W := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro _F _V _Tensor _Weak
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let D := S.nativeEnd
  let m := S.order
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
  let cf {p : ℕ} (a : Tensor p) (q : P) (β : Fin p → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b a q β l
  let readEq (a : P) {p : ℕ} (U W : Tensor p) :=
    ∀ (β : Fin p → Fin 4) (l : Fin r), ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ O a → cf U a β l z = cf W a β l z
  let Weak (p : ℕ) (U : Tensor p) (W : Tensor (p+1)) :=
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b U W
  have step {p : ℕ} (a : P) (A B : Tensor p) (U W : Tensor (p+1))
      (hA : Weak p A U) (hB : Weak p B W) (hAB : readEq a A B) :
      readEq a U W := by
    intro β l
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin (p+1) → Fin 4) = β := Fin.cons_self_tail β
    refine originalScalarWeakRead_uniqueOnItsChart (O a)
      (EndTensorChartWeakGreen.chartDomain_isOpen E H a) (cf U a β l) (cf W a β l)
      (hA.2.1 a β l) (hB.2.1 a β l) ?_
    intro test ht hc hs
    have eqPair (δ : Fin p → Fin 4) (c : Fin r) (k : Model 4 → ℝ)
        (hk : Function.support k ⊆ O a) :
        (∫ z, cf A a δ c z * k z) = ∫ z, cf B a δ c z * k z := by
      apply integral_congr_ae
      filter_upwards [hAB δ c] with z hz
      by_cases hzO : z ∈ O a
      · rw [hz hzO]
      · have hkz : k z = 0 := by
          by_contra h
          exact hzO (hk h)
        rw [hkz, mul_zero, mul_zero]
    let deriv := fun z : Model 4 =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
    have hd : Function.support deriv ⊆ O a := by
      intro z hz
      apply hs
      apply support_fderiv_subset ℝ
      intro h
      exact hz (by simp [deriv,h])
    let cn (c : Fin r) (z : Model 4) :=
      CovariantWeakSobolev.connectionCoefficient F D.val b a i l c z
    let ch (s : Fin p) (j : Fin 4) (z : Model 4) :=
      CovariantSobolev.christoffel g a z j i (d s)
    have testSupport (k : Model 4 → ℝ) :
        Function.support (fun z => k z * test z) ⊆ O a := by
      intro z hz
      apply hs
      apply subset_closure
      intro hz0
      exact hz (by simp [hz0])
    have hConn : (∑ c : Fin r, ∫ z, cf A a d c z * (cn c z * test z)) =
        ∑ c : Fin r, ∫ z, cf B a d c z * (cn c z * test z) := by
      apply Finset.sum_congr rfl
      exact fun c _ => eqPair d c _ (testSupport (cn c))
    have hChrist : (∑ s : Fin p, ∑ j : Fin 4,
        ∫ z, cf A a (Function.update d s j) l z * (ch s j z * test z)) =
        ∑ s : Fin p, ∑ j : Fin 4,
          ∫ z, cf B a (Function.update d s j) l z * (ch s j z * test z) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      exact fun j _ => eqPair (Function.update d s j) l _ (testSupport (ch s j))
    have pairA := (PositiveWeakJetLimits.weakPartial_integral_decompose E H g Aref D
      A U hA.1 hA.2.1 a i d l test ht hc hs).symm.trans (hA.2.2 a i d l test ht hc hs)
    have pairB := (PositiveWeakJetLimits.weakPartial_integral_decompose E H g Aref D
      B W hB.1 hB.2.1 a i d l test ht hc hs).symm.trans (hB.2.2 a i d l test ht hc hs)
    change (∫ z, cf U a (Fin.cases i d) l z * test z) -
        (∑ c : Fin r, ∫ z, cf A a d c z * (cn c z * test z)) +
        (∑ s : Fin p, ∑ j : Fin 4, ∫ z, cf A a (Function.update d s j) l z * (ch s j z * test z)) =
        -(∫ z, cf A a d l z * deriv z) at pairA
    change (∫ z, cf W a (Fin.cases i d) l z * test z) -
        (∑ c : Fin r, ∫ z, cf B a d c z * (cn c z * test z)) +
        (∑ s : Fin p, ∑ j : Fin 4, ∫ z, cf B a (Function.update d s j) l z * (ch s j z * test z)) =
        -(∫ z, cf B a d l z * deriv z) at pairB
    rw [hβ,hConn,hChrist,eqPair d l deriv hd] at pairA
    rw [hβ] at pairB
    exact sub_left_inj.mp (add_right_cancel (pairA.trans pairB.symm))
  intro p
  exact @step p

set_option linter.style.haveILetI false in
private theorem native_end_chart_coefficients_determine_ae :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  S.GeometryConditions →
  ∀ {p : ℕ} (U W : Tensor p), (∀ a : P, NativeEndChartReadEq S a U W) →
    ∀ᵐ q ∂μ, U q = W q := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro _V _Tensor hGeom
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let D := S.nativeEnd
  let m := S.order
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
  let cf {p : ℕ} (a : Tensor p) (q : P) (β : Fin p → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b a q β l
  let readEq (a : P) {p : ℕ} (U W : Tensor p) :=
    ∀ (β : Fin p → Fin 4) (l : Fin r), ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ O a → cf U a β l z = cf W a β l z
  let Weak (p : ℕ) (U : Tensor p) (W : Tensor (p+1)) :=
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b U W
  have readsDetermine {p : ℕ} (U W : Tensor p) (h : ∀ a : P, readEq a U W) :
      ∀ᵐ q ∂μ, U q = W q := by
    let N := CountableChartCover.patches (H := Model 4) (F := F) (V := V)
    have hPatch (n : ℕ) : ∀ᵐ q ∂μ, q ∈ N n → U q = W q := by
      cases hn : CountableChartCover.centers (H := Model 4) (F := F) (V := V) n with
      | none => exact Eventually.of_forall (fun q hq => by simp [N,CountableChartCover.patches,hn] at hq)
      | some a =>
        let e := extChartAt (𝓡 4) a
        let f := trivializationAt F V a
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin p → Fin 4) (l : Fin r), q ∈ e.source →
            e q ∈ O a → cf U a β l (e q) = cf W a β l (e q) :=
          ae_all_iff.mpr fun β => ae_all_iff.mpr fun l =>
            originalChartLebesgueAE_returnsToMetricVolume S hGeom a _ (h a β l)
        filter_upwards [hAll] with q hq hN
        have hBoth : q ∈ (chartAt (Model 4) a).source ∩ f.baseSet := by
          simpa only [N,CountableChartCover.patches,hn,CountableChartCover.neighborhood] using hN
        have hS : q ∈ e.source := by simpa only [e,extChartAt_source] using hBoth.1
        let z := e q
        let y := e.symm z
        have hy : y = q := e.left_inv hS
        have hz : z ∈ e.target := e.map_source hS
        have hBase : y ∈ f.baseSet := hy ▸ hBoth.2
        have hDomain : z ∈ O a := ⟨hz,hBase⟩
        have hEq : U y = W y := by
          apply ContinuousMultilinearMap.toMultilinearMap_injective
          apply Module.Basis.ext_multilinear (fun _ : Fin p => originalActualTangentChartBasis a z hz)
          intro β
          simp only [originalActualTangentChartBasis_value]
          let L := f.continuousLinearEquivAt ℝ y hBase
          apply L.injective
          apply b.repr.injective
          ext l
          have e₁ := hq β l hS hDomain
          change b.repr (f ⟨y,U y (fun j => chartFrame a z (β j))⟩).2 l =
            b.repr (f ⟨y,W y (fun j => chartFrame a z (β j))⟩).2 l at e₁
          rw [← f.continuousLinearMapAt_apply_of_mem ℝ hBase,
            ← f.continuousLinearMapAt_apply_of_mem ℝ hBase] at e₁
          have hL : (L : V y →L[ℝ] F) = f.continuousLinearMapAt ℝ y :=
            f.coe_continuousLinearEquivAt_eq' (R := ℝ) hBase
          change b.repr (L (U y (fun j => chartFrame a z (β j)))) l =
            b.repr (L (W y (fun j => chartFrame a z (β j)))) l
          have hAt (k : V y) : L k = f.continuousLinearMapAt ℝ y k :=
            congrArg (fun A : V y →L[ℝ] F => A k) hL
          rw [hAt,hAt]
          exact e₁
        rwa [hy] at hEq
    filter_upwards [ae_all_iff.mpr hPatch] with q hq
    obtain ⟨n,hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := F) (V := V) q
    exact hq n hn
  intro p
  exact @readsDetermine p

private theorem native_weighted_readout_eq_of_ae
    {n r p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (g : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (μ : Measure M) (A B : CovariantSobolev.Tensor (n := n) (V := V) p)
    (hAB : ∀ᵐ q ∂μ, A q = B q) :
    CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) A =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) B := by
  filter_upwards [hAB] with q hq
  let read (T : TangentSpace (𝓡 n) q [×p]→L[ℝ] V q) :
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
    WithLp.toLp 2 (fun i => 1 * CovariantSobolev.metricFiberCoefficient F b q
      (T (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2)
  exact congrArg read hq

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency true in
set_option linter.style.haveILetI false in
private theorem gauge_readout_is_injective :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  S.GeometryConditions →
    Function.Injective (ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd S.order) := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hGeom x y hxy
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let D := S.nativeEnd
  let m := S.order
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let readEq {p : ℕ} (a : P) (T U : Tensor p) := NativeEndChartReadEq S a T U
  have hG : x.val.1 = y.val.1 := hxy
  obtain ⟨_,Fx,_,_,_,hFx,hx0,hxS,_⟩ :=
    GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ Aref D m hGeom.volume x
  obtain ⟨_,Fy,_,_,_,hFy,hy0,hyS,_⟩ :=
    GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ Aref D m hGeom.volume y
  let Rx := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis Fx
  let Ry := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis Fy
  have hReads (a : P) (n : ℕ) : ∀ hn : n < m, readEq a (Rx ⟨n,hn⟩) (Ry ⟨n,hn⟩) := by
    induction n with
    | zero =>
      intro hn
      have hZero : readEq a (ASDWeightedGauge.gaugeTensor E x.val.1)
          (ASDWeightedGauge.gaugeTensor E y.val.1) := by
        rw [hG]
        exact fun _ _ => Eventually.of_forall (fun _ _ => rfl)
      exact @native_end_weak_step_unique K disk ν omega S 0 a
        (ASDWeightedGauge.gaugeTensor E x.val.1) (ASDWeightedGauge.gaugeTensor E y.val.1)
        (Rx ⟨0,hn⟩) (Ry ⟨0,hn⟩) (hx0 hn) (hy0 hn) hZero
    | succ n ih =>
      intro hn
      have hn' : n < m := Nat.lt_of_succ_lt hn
      exact @native_end_weak_step_unique K disk ν omega S
        (CovariantSobolev.tensorRank 0 (n+1)) a
        (Rx ⟨n,hn'⟩) (Ry ⟨n,hn'⟩) (Rx ⟨n+1,hn⟩) (Ry ⟨n+1,hn⟩)
        (hxS ⟨n,hn'⟩ hn) (hyS ⟨n,hn'⟩ hn) (ih hn')
  have hSlots : x.val.2 = y.val.2 := by
    apply PiLp.ext
    intro j
    have ht : ∀ᵐ q ∂μ, Rx j q = Ry j q :=
      @native_end_chart_coefficients_determine_ae K disk ν omega S hGeom
        (CovariantSobolev.tensorRank 0 (j.val+1)) (Rx j) (Ry j)
        (fun a => hReads a j.val j.isLt)
    let read (T : Tensor (CovariantSobolev.tensorRank 0 (j.val+1))) :=
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) T
    have hRx : read (Rx j) =ᵐ[μ] fun q => x.val.2.ofLp j q :=
      (hFx j).2.1
    have hRy : read (Ry j) =ᵐ[μ] fun q => y.val.2.ofLp j q :=
      (hFy j).2.1
    have hRead : read (Rx j) =ᵐ[μ] read (Ry j) := by
      letI : ∀ q : P, InnerProductSpace ℝ (V q) := fun q =>
        inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.FrobeniusEnd (E.Fiber q)))
      exact native_weighted_readout_eq_of_ae (V := V) F g b μ (Rx j) (Ry j) ht
    exact Lp.ext (hRx.symm.trans (hRead.trans hRy))
  exact Subtype.ext (Prod.ext hG hSlots)

private def ActualGaugePositiveJetContract : Prop :=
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Slot := fun j : Fin m =>
    CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1);
  let lowIdx (j : Fin (m-1)) : Fin m := ⟨j.val,by
    have hj := j.isLt
    omega⟩;
  let nextIdx (j : Fin (m-1)) : Fin m := ⟨j.val+1,by
    have hj := j.isLt
    omega⟩;
  let Gauge := S.Gauge;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let jread := fun (u : Gauge) (j : Fin m) => u.val.2.ofLp j;
  ∃ (lift4 : ∀ j : Fin (m-1), Gauge → Lp (Slot (lowIdx j)) 4 μ)
    (one : Gauge) (inv : Gauge → Gauge) (mul : Gauge → Gauge → Gauge),
    (∀ j : Fin (m-1), ∃ C : ℝ, 0 < C ∧
      (∀ u : Gauge, (fun q : P => lift4 j u q) =ᵐ[μ] (fun q : P => jread u (lowIdx j) q)) ∧
      (∀ u v : Gauge,
        ‖lift4 j u - lift4 j v‖ ≤ C *
          (‖jread u (lowIdx j) - jread v (lowIdx j)‖ +
            ‖jread u (nextIdx j) - jread v (nextIdx j)‖))) ∧
    gm one = ASDWeightedGauge.ContinuousGauge.identity E ∧
    (∀ u, gm (inv u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) ∧
    (∀ u v, gm (mul u v) = ASDWeightedGauge.ContinuousGauge.compose E (gm u) (gm v)) ∧
    Function.Injective gm

theorem the_original_gauge_has_its_positive_jet_products_and_literal_group_operations :
    ActualGaugePositiveJetContract := by
  classical
  intro K disk ν omega S
  dsimp only
  intro hGeom hTan hEnd
  obtain ⟨lift4,h4⟩ := original_gauge_same_slot_l4_lifts S hGeom
  obtain ⟨one,hone⟩ := original_identity_core S
  choose inv hinv using actual_gauge_inverse_in_same_closure S
  have hm := actual_gauge_compose_in_same_closure S hTan hEnd lift4 h4
  choose mul hmul using hm
  exact ⟨lift4,one,inv,mul,h4,hone,hinv,hmul,gauge_readout_is_injective S hGeom⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
