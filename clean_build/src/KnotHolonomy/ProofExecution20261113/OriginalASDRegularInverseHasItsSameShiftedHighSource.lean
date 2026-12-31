import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTruncationCommutesWithTheSameThreePhysicalCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsSameOrdinaryWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularInverseHasItsSameShiftedHighSource

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1460:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cd799e032880_B1460_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

private abbrev E4 := Model 4
private abbrev Word := List (Fin 4)
private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev der {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (direction i)
private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Set E4) (v : E4 → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B
private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : Set E4) (k : ℕ) (jets : Word → Lp F 2 (volume.restrict B)) :=
  ∀ (w : Word) (i : Fin 4), w.length < k → ∀ v, Test B v →
    (∫ x, inner ℝ (jets (i :: w) x) (v x) ∂volume.restrict B) =
      -(∫ x, inner ℝ (jets w x) (der i v x) ∂volume.restrict B)

private theorem reindex_weak {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [InnerProductSpace ℝ A] [InnerProductSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] F) {B : Set E4} {k : ℕ} {jets : Word → Lp A 2 (volume.restrict B)}
    (hWeak : Weak B k jets) :
    Weak B k (fun w => e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) := by
  intro w i hw v hv
  let v' : E4 → A := e.symm ∘ v
  have hs : tsupport v' ⊆ tsupport v := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by
      change e.symm (v x) = 0
      rw [image_eq_zero_of_notMem_tsupport hn,map_zero])
  have hv' : Test B v' :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩
  have hδ : ∀ x, der i v' x = e.symm (der i v x) := by
    intro x
    change fderiv ℝ (e.symm.toLinearIsometry.toContinuousLinearMap ∘ v) x (direction i) = _
    rw [fderiv_comp x e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
      (hv.1.differentiable (by simp) x),e.symm.toLinearIsometry.toContinuousLinearMap.fderiv]
    rfl
  have hLeft :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets (i :: w) x) (v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets (i :: w))] with x hx
    exact (congrArg (fun a : F => inner ℝ a (v x)) hx).trans (e.inner_map_eq_flip _ _)
  have hRight :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets w x) (der i v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets w)] with x hx
    exact (congrArg (fun a : F => inner ℝ a (der i v x)) hx).trans
      ((e.inner_map_eq_flip _ _).trans (congrArg (inner ℝ (jets w x)) (hδ x).symm))
  change (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) =
      -(∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B)
  rw [hLeft,hRight]
  exact hWeak w i hw v' hv'

private theorem reindex_bound {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F)
    {μ : Measure E4} (u : Lp A 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp u‖ ≤ ‖u‖ := by
  have he : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    refine e.toLinearIsometry.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => ?_
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [e.norm_map,one_mul]
  exact (e.toLinearIsometry.toContinuousLinearMap.norm_compLp_le u).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u))


private theorem finite_word_upper (k : ℕ) (b : Word → ℝ) :
    ∃ D > (0 : ℝ), ∀ w, w.length ≤ k → b w ≤ D := by
  let A := Σ n : Fin (k+1), Fin n.val → Fin 4
  let measure (a : A) := |b (List.ofFn a.2)|
  let D := (∑ a : A, measure a) + 1
  have hSum : 0 ≤ ∑ a : A, measure a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D,by dsimp [D]; linarith,?_⟩
  intro w hw
  let v : A := ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩
  have hv : measure v = |b w| := by simp [measure,v]
  calc
    b w ≤ measure v := hv ▸ le_abs_self _
    _ ≤ ∑ a : A, measure a :=
      Finset.single_le_sum (f := measure) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    _ ≤ D := le_add_of_nonneg_right zero_le_one


private def affine (x₀ : E4) (L : E4 ≃L[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := fun x => x₀ + L x
  invFun := fun x => L.symm (x - x₀)
  left_inv := fun x => by simp
  right_inv := fun x => by simp only [ContinuousLinearEquiv.apply_symm_apply]; abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)


private theorem affine_volume (x0 : E4) (L : E4 ≃L[ℝ] E4) :
    0 < |LinearMap.det L.toLinearEquiv.toLinearMap| ∧
    Measure.map (affine x0 L) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|)⁻¹ • volume := by
  let A := L.toLinearEquiv.toLinearMap
  have hA : LinearMap.det A ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨abs_pos.mpr hA, ?_⟩
  have hmap : Measure.map (L : E4 → E4) (volume : Measure E4) =
      ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hA
  have ht : Measurable (x0 + ·) := measurable_const.add measurable_id
  change Measure.map ((x0 + ·) ∘ L) _ = ENNReal.ofReal (|LinearMap.det A|)⁻¹ • volume
  rw [← Measure.map_map ht L.continuous.measurable, hmap, Measure.map_smul _ ht.aemeasurable,
    (measurePreserving_add_left (volume : Measure E4) x0).map_eq, abs_inv]

section Pairing
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev testDerivative (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

private def pairing (μ : Measure E4) (a : Lp F 2 μ) (v : E4 → F) : ℝ :=
  ∫ x, inner ℝ (a x) (v x) ∂μ


private theorem pairing_integrable {μ : Measure E4} (a : Lp F 2 μ) {v : E4 → F}
    (hv : MemLp v 2 μ) : Integrable (fun x => inner ℝ (a x) (v x)) μ :=
  ((Lp.memLp a).norm.integrable_mul hv.norm).mono'
    ((Lp.memLp a).aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (a x) (v x))

private theorem pairing_sub {μ : Measure E4} {v : E4 → F} (hv : MemLp v 2 μ) (a b : Lp F 2 μ) :
    pairing μ (a - b) v = pairing μ a v - pairing μ b v := by
  unfold pairing
  calc
    _ = ∫ x, inner ℝ (a x) (v x) - inner ℝ (b x) (v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub a b] with x hx
      rw [show (a - b) x = a x - b x from hx,inner_sub_left]
    _ = _ := integral_sub (pairing_integrable a hv) (pairing_integrable b hv)

private theorem pairing_smul {μ : Measure E4} (v : E4 → F) (c : ℝ) (a : Lp F 2 μ) :
    pairing μ (c • a) v = c * pairing μ a v := by
  unfold pairing
  calc
    _ = ∫ x, c * inner ℝ (a x) (v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c a] with x hx
      rw [show (c • a) x = c • a x from hx,real_inner_smul_left]
    _ = _ := integral_const_mul c _

private theorem compact_test_and_direction_memLp {B : Set E4} {v : E4 → F}
    (hv : Test B v) (i : Fin 4) :
    MemLp v 2 (volume.restrict B) ∧ MemLp (testDerivative i v) 2 (volume.restrict B) := by
  have hd : ContDiff ℝ ∞ (testDerivative i v) :=
    (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hs : tsupport (testDerivative i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ _
  have hc : HasCompactSupport (testDerivative i v) :=
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs
  have h1 : MemLp v 2 (volume : Measure E4) := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have h2 : MemLp (testDerivative i v) 2 (volume : Measure E4) :=
    hd.continuous.memLp_of_hasCompactSupport hc
  exact ⟨h1.mono_measure Measure.restrict_le_self,h2.mono_measure Measure.restrict_le_self⟩


end Pairing

private theorem weak_sub_smul {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Set E4} {m : ℕ} (target cart : Word → Lp F 2 (volume.restrict B))
    (ht : Weak B m target) (hc : Weak B m cart) (b : ℝ) :
    Weak B m (fun w => target w - b • cart w) := by
  intro w i hm v hv
  obtain ⟨hvMem, hdMem⟩ := compact_test_and_direction_memLp hv i
  have hT := ht w i hm v hv
  have hC := hc w i hm v hv
  change pairing (volume.restrict B) (target (i :: w) - b • cart (i :: w)) v =
    -pairing (volume.restrict B) (target w - b • cart w) (testDerivative i v)
  simp only [pairing_sub hvMem, pairing_sub hdMem, pairing_smul]
  change pairing (volume.restrict B) (target (i :: w)) v =
    -pairing (volume.restrict B) (target w) (testDerivative i v) at hT
  change pairing (volume.restrict B) (cart (i :: w)) v =
    -pairing (volume.restrict B) (cart w) (testDerivative i v) at hC
  rw [hT, hC]
  ring

private theorem affine_weak_transport (r m : ℕ) (p : E4) (L : E4 ≃L[ℝ] E4)
    (O B : Set E4) (hO : IsOpen O) (hB : (fun x : E4 => p + L x) ⁻¹' O = B) :
    let F := EuclideanSpace ℝ (Fin r)
    let fld := (volume : Measure E4).restrict O
    let flat := (volume : Measure E4).restrict B
    ∃ C > (0 : ℝ), ∃ move : (Word → Lp F 2 fld) → Word → Lp F 2 flat,
      (∀ jets, Weak O m jets → Weak B m (move jets)) ∧
      (∀ jets (f : E4 → F), (fun z : E4 => jets [] z) =ᵐ[fld] f →
        (fun x : E4 => move jets [] x) =ᵐ[flat] fun x => f (p + L x)) ∧
      ∀ jets w, w.length ≤ m →
        ‖move jets w‖ ≤ C * ∑ j : Fin w.length → Fin 4, ‖jets (List.ofFn j)‖ := by
  intro F fld flat
  subst B
  obtain ⟨hJac, hVol⟩ := affine_volume p L
  obtain ⟨pull, hpull, _, hTransforms⟩ :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r p L hJac hVol O hO
  let move (jets : Word → Lp F 2 fld) (w : Word) : Lp F 2 flat :=
    ∑ a : Fin w.length → Fin 4, (∏ j : Fin w.length, (L (direction (w.get j))).ofLp (a j)) •
      pull (jets (List.ofFn a))
  obtain ⟨hEmpty, _, _, _, perOrder⟩ := hTransforms
  obtain ⟨C, hC, hWeak, _, hBound, _⟩ := perOrder m
  let e := affine p L
  have hRestr : Measure.map e flat = ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • fld := by
    change Measure.map e (volume.restrict (e ⁻¹' O)) = _ 
    rw [← e.measurableEmbedding.restrict_map, hVol, Measure.restrict_smul]
  have hQmp : Measure.QuasiMeasurePreserving e flat fld :=
    ⟨e.continuous.measurable, hRestr.symm ▸ Measure.smul_absolutelyContinuous⟩
  refine ⟨C,hC,move,?_,?_,?_⟩
  · intro jets hj
    exact (hWeak jets).mp hj
  · intro jets f h
    have hz : move jets [] = pull (jets []) := hEmpty jets
    rw [hz]
    exact (hpull (jets [])).trans (hQmp.ae h)
  · intro jets w
    induction w using List.ofFnRec with
    | h k i =>
      intro hw
      have hlen : (List.ofFn i).length = k := List.length_ofFn
      have hsum := congrArg (fun n : ℕ => ∑ j : Fin n → Fin 4, ‖jets (List.ofFn j)‖) hlen
      rw [hsum]
      exact hBound jets k i (hlen ▸ hw)

private theorem cancel_weight {Z : Type} [AddCommGroup Z] [Module ℝ Z] (w : ℝ)
    (hw : w ≠ 0) (v : Z) : w⁻¹ • (w • v) = v := by
  rw [smul_smul, inv_mul_cancel₀ hw, one_smul]

private theorem weight_subtract {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (w b : ℝ) (p q : Z) :
    w • (p + (-b) • q) = w • p - b • (w • q) := by
  rw [neg_smul, ← sub_eq_add_neg, smul_sub, smul_comm w b]

private theorem shift_bound {D N M y b t c : ℝ}
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hM : 0 ≤ M) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (ht : t ≤ D * (N * y)) (hc : c ≤ M) :
    t + b*c ≤ (D*N + M) * (y+b) := by
  have h₁ := add_le_add ht (mul_le_mul_of_nonneg_left hc hb)
  have h₂ : 0 ≤ D*N*b + M*y :=
    add_nonneg (mul_nonneg (mul_nonneg hD hN) hb) (mul_nonneg hM hy)
  exact h₁.trans (by nlinarith only [h₂])

run_cmd recordBoundary "AFFINE_TRANSPORT_AND_WEAK_DIFFERENCE"

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_actual_regular_chart_right_hand_side_is_the_same_high_target_minus_its_cartan_column :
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
  let Aref := S.reference.val.val;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let μ := S.measure;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet := fun k => ASDDomains.JetSpace μ 0 k;
      let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 0;
      let Phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 0 S.weight;
      ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E)
        (DA : ASDAdjoint.NativeAdjointConnection E J Aactual.val.val),
        let ΔA := scalarNativeDeltaCore E J g Aactual.val.val DA;
        let cartForce : Tensor := fun q => (S.weight q)⁻¹ • ΔA cR q;
        ∀ (m : ℕ) (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)) (Ym : Submodule ℝ (Jet m)),
          (Y : Set (Jet 0)) = Native 0 → (Ym : Set (Jet m)) = Native m →
          ∀ (Tlow : Ym →L[ℝ] Y), (∀ y : Ym, (Tlow y).val.ofLp 0 = y.val.ofLp 0) →
          ∀ (encY : Y ≃ₜ Sob) (readY : Y → Tensor),
            (∀ y, (encY y).val = y.val) → (∀ y, Phys (encY y) (readY y)) →
            (∀ (y y' : Y) (b : ℝ), readY (y+b•y') = readY y+b•readY y') →
            ∀ (gR : ℝ →L[ℝ] Y) (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
              (∀ᵐ q ∂μ, readY (gR 1) q 0 = ΔA cR q 0) →
              ∀ a : P,
                let V := Model 4;
                let W₀ := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
                let F := EuclideanSpace ℝ (Fin (Fintype.card (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0)));
                let c := extChartAt (𝓡 4) a;
                let U := AdjointTensorChartReadout.chartDomain E J a;
                let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad);
                let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                let δ := fun (i : Fin 4) (h : V → F) x => fderiv ℝ h x (dir i);
                let vol := (volume : Measure V);
                ∀ (L : V ≃L[ℝ] V) (R : W₀ ≃ₗᵢ[ℝ] F) (Uhat : Set V),
                  let coord := fun x : V => c a + L x;
                  let qMap := fun x : V => c.symm (coord x);
                  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                  let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x);
                  let physHat := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
                  IsOpen Uhat → Set.MapsTo coord Uhat U →
                  ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
                  Measure.map qMap physHat = μ.restrict (c.source ∩ c ⁻¹' (coord '' Uhat)) →
                  ∀ r : ℝ, 0 < r → Metric.closedBall (0 : V) r ⊆ Uhat →
                    let B := Metric.ball (0 : V) r;
                    let flat := vol.restrict B;
                    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                    let Weak := fun (jets : List (Fin 4) → Lp F 2 flat) =>
                      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
                        ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                          (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                            -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat);
                    ∃ C > (0 : ℝ), ∃ cart : List (Fin 4) → Lp F 2 flat,
                      Weak cart ∧
                      (fun x : V => cart [] x) =ᵐ[flat] (fun x => R (read0 cartForce (coord x))) ∧
                      ∀ y : Ym,
                        let y₀ := Tlow y;
                        let b := (WithLp.ofLp (Rfull.symm y₀)).2;
                        let unweight := fun q : P => (S.weight q)⁻¹ • readY y₀ q;
                        let force := fun q : P => (S.weight q)⁻¹ • readY (y₀-gR b) q;
                        ∃ (target source : List (Fin 4) → Lp F 2 flat),
                          Weak target ∧ Weak source ∧
                          (fun x : V => target [] x) =ᵐ[flat] (fun x => R (read0 unweight (coord x))) ∧
                          (∀ word, source word = target word - b • cart word) ∧
                          (fun x : V => source [] x) =ᵐ[flat] (fun x => R (read0 force (coord x))) ∧
                          (∀ word, word.length ≤ m → ‖source word‖ ≤ C * (‖y‖ + |b|)) ∧
                          ∀ fB : Lp F 2 phys,
                            (fun x : V => fB x) =ᵐ[phys] (fun x => R (read0 force (coord x))) →
                            (fun x : V => source [] x) =ᵐ[flat] (fun x => fB x) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J Aref g Dref ad hGeom hw hWpos cyl em off region readTime
    hOpen hDisj hRegion hTime ζ hζSmooth hζ χ cR μ Tensor Jet Native Sob Phys
    Aactual DA ΔA cartForce m X Y Ym hY hYm Tlow hTlow encY readY hEnc hPhysical
    hReadAdd gR Rfull hCartPhysical a V W₀ F c U read0 dir δ vol
    L R Uhat coord qMap jac ρ physHat hOpenHat hMaps hρ hρpos hMap r hr hClose B flat phys WeakOut
  obtain ⟨_, hCartAll⟩ :=
    OriginalASDActualCartanColumnHasItsSameOrdinaryWeakJets.the_actual_normalized_cartan_column_is_smooth_and_has_all_its_same_regular_chart_jets
      S hGeom hw hWpos region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ
  obtain ⟨_, _, hCartOn⟩ := hCartAll Aactual DA a
  obtain ⟨_, hCartJets⟩ := hCartOn L R Uhat hOpenHat hMaps
  obtain ⟨cart, hCartReads, hCartWeak, _⟩ := hCartJets (0 : V) r hr hClose
  have hCweak : WeakOut cart := fun w i _ v hv hc hs => hCartWeak w i v hv hc hs
  have hCread : (fun x : V => cart [] x) =ᵐ[flat] (fun x => R (read0 cartForce (coord x))) :=
    hCartReads []
  let e := affine (c a) L
  let Q := coord '' Metric.closedBall (0 : V) r
  let O := coord '' B
  have hQU : Q ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hMaps (hClose hx)
  have hQ : IsCompact Q := (isCompact_closedBall (0 : V) r).image e.continuous
  have hO : IsOpen O := e.isOpenMap B Metric.isOpen_ball
  have hOQ : O ⊆ Q := Set.image_mono Metric.ball_subset_closedBall
  have hPre : coord ⁻¹' O = B := Set.preimage_image_eq _ e.injective
  obtain ⟨D, hD, native, hNativeBound, _, hNativeWeak, hNativeZero⟩ :=
    OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets.the_same_completed_regular_scalar_target_has_every_ordered_read_and_its_actual_physical_zero
      S hGeom hw hWpos a Q O hQ hQU hO hOQ m Ym hYm
  let fld := vol.restrict O
  let rotate (y : Ym) (w : Word) : Lp F 2 fld :=
    R.toLinearIsometry.toContinuousLinearMap.compLp (native w y)
  have hRotWeak (y : Ym) : Weak O m (rotate y) :=
    reindex_weak R (fun w i h v hv => hNativeWeak y w i h v hv.1 hv.2.1 hv.2.2)
  have hRotBound (y : Ym) (w : Word) (hh : w.length ≤ m) : ‖rotate y w‖ ≤ D * ‖y‖ :=
    (reindex_bound R (native w y)).trans (hNativeBound w hh y)
  obtain ⟨A, hA, move, hMoveWeak, hMoveZero, hMoveBound⟩ :=
    affine_weak_transport (Fintype.card (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0))
      m (c a) L O B hO hPre
  obtain ⟨N, hN, hNbound⟩ := finite_word_upper m
    (fun w => (Fintype.card (Fin w.length → Fin 4) : ℝ))
  obtain ⟨M, hM, hMbound⟩ := finite_word_upper m (fun w => ‖cart w‖)
  run_tac liftM (recordBoundary "SAME_ACTUAL_HIGH_AND_CARTAN_JET_ARRAYS")
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBsub : B ⊆ Uhat := Metric.ball_subset_closedBall.trans hClose
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp e.continuous.continuousOn
      (fun _ hx => (hMaps hx).1)
  have hqBase : AEMeasurable qMap (vol.restrict Uhat) :=
    aemeasurable_restrict_of_measurable_subtype hOpenHat.measurableSet hqCont.domRestrict.measurable
  have hqHat : AEMeasurable qMap physHat :=
    hqBase.mono_ac (withDensity_absolutelyContinuous _ _)
  have hpRestr : phys = physHat.restrict B := by
    change flat.withDensity _ = ((vol.restrict Uhat).withDensity _).restrict B
    rw [restrict_withDensity hBopen.measurableSet, Measure.restrict_restrict_of_subset hBsub]
  have hρMeas : AEMeasurable ρ flat :=
    aemeasurable_restrict_of_measurable_subtype hBopen.measurableSet
      ((hρ.continuousOn.mono hBsub).domRestrict.measurable)
  have hAC : flat ≪ phys := withDensity_absolutelyContinuous' hρMeas.ennreal_ofReal (by
    filter_upwards [ae_restrict_mem (μ := vol) hBopen.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hρpos x (hBsub hx))).ne')
  have hPull {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ x ∂flat, p (qMap x) := by
    have hF : ∀ᵐ q ∂Measure.map qMap physHat, p q := by
      rw [hMap]
      exact hp.filter_mono (ae_mono Measure.restrict_le_self)
    have hR := (ae_of_ae_map hqHat hF).filter_mono (ae_mono
      (show phys ≤ physHat from hpRestr.symm ▸ Measure.restrict_le_self))
    exact hR.filter_mono hAC.ae_le
  run_tac liftM (recordBoundary "SAME_MEASURABLE_CHART_AND_POSITIVE_PHYSICAL_DENSITY")
  let C := A * (N * D) + M
  refine ⟨C, add_pos (mul_pos hA (mul_pos hN hD)) hM, cart, hCweak, hCread, ?_⟩
  intro y y₀ b unweight force
  let cRead (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 0) ad g q ASDDomains.coefficientBasis
  have hPhys := hPhysical y₀
  change
    (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) (readY y₀) q) =ᵐ[μ] (fun q => S.weight q • (encY y₀).val.ofLp 0 q) at hPhys
  have hRead : (fun q => cRead q (unweight q)) =ᵐ[μ] (fun q => y.val.ofLp 0 q) := by
    filter_upwards [hPhys] with q hq
    have hCP : cRead q (readY y₀ q) =
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) (readY y₀) q := by
      dsimp only [cRead]
      rw [CFCMetricReadout.originalTensorReadout_full_value]
      simp [CovariantWeakSobolev.weightedTensor]
    have hv : (encY y₀).val.ofLp 0 q = y.val.ofLp 0 q := by
      rw [hEnc y₀]
      exact congrArg (fun u : Lp _ 2 μ => u q) (hTlow y)
    let v : W₀ := y.val.ofLp 0 q
    have hc : cRead q (readY y₀ q) = S.weight q • v :=
      hCP.trans (hq.trans (congrArg (fun t : W₀ => S.weight q • t) hv))
    have hScale : cRead q ((S.weight q)⁻¹ • readY y₀ q) =
        (S.weight q)⁻¹ • cRead q (readY y₀ q) :=
      (cRead q).map_smul (S.weight q)⁻¹ (readY y₀ q)
    have hValue : (S.weight q)⁻¹ • cRead q (readY y₀ q) =
        (S.weight q)⁻¹ • (S.weight q • v) :=
      congrArg (fun t : W₀ => (S.weight q)⁻¹ • t) hc
    have hCancel : (S.weight q)⁻¹ • (S.weight q • v) = v :=
      cancel_weight (S.weight q) (hWpos q).ne' v
    exact hScale.trans (hValue.trans hCancel)
  have hRotZero : (fun x : V => rotate y [] x) =ᵐ[fld] (fun x => R (read0 unweight x)) := by
    filter_upwards [R.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (native [] y),
      hNativeZero y unweight hRead] with x hx hy
    exact hx.trans (congrArg R hy)
  let target := move (rotate y)
  let source := fun w : Word => target w - b • cart w
  have ht : WeakOut target := by
    have h := hMoveWeak (rotate y) (hRotWeak y)
    exact fun w i hm v hv hc hs => h w i hm v ⟨hv,hc,hs⟩
  have hs : WeakOut source := by
    have hwk := weak_sub_smul target cart
      (fun w i hm v hv => ht w i hm v hv.1 hv.2.1 hv.2.2)
      (fun w i hm v hv => hCweak w i hm v hv.1 hv.2.1 hv.2.2) b
    exact fun w i hm v hv hc hsup => hwk w i hm v ⟨hv,hc,hsup⟩
  have hTread : (fun x : V => target [] x) =ᵐ[flat] (fun x => R (read0 unweight (coord x))) :=
    hMoveZero (rotate y) (fun x => R (read0 unweight x)) hRotZero
  have hGR : gR b = b • gR 1 := by
    calc
      _ = gR (b • (1 : ℝ)) := congrArg gR (by simp [smul_eq_mul])
      _ = _ := map_smul gR b 1
  have hDom : y₀ - gR b = y₀ + (-b) • gR 1 := by
    rw [hGR, neg_smul, sub_eq_add_neg]
  have hForm := (congrArg readY hDom).trans (hReadAdd y₀ (gR 1) (-b))
  let shifted : Tensor := unweight - b • cartForce
  have hShift : ∀ᵐ x ∂flat, R (read0 force (coord x)) = R (read0 unweight (coord x)) -
      b • R (read0 cartForce (coord x)) := by
    filter_upwards [hPull hCartPhysical] with x hx
    let z : V := coord x
    let q : P := qMap x
    have hFiber : readY (gR 1) q = ΔA cR q := by
      apply ContinuousMultilinearMap.ext
      intro v
      have hV : v = 0 := funext fun j => Fin.elim0 j
      simpa only [hV] using hx
    have hPoint : force q = shifted q := by
      have hEq := congrFun hForm q
      change (S.weight q)⁻¹ • readY (y₀ - gR b) q =
        (S.weight q)⁻¹ • readY y₀ q - b • ((S.weight q)⁻¹ • ΔA cR q)
      change readY (y₀ - gR b) q = readY y₀ q + (-b) • readY (gR 1) q at hEq
      have hSame := hEq.trans (congrArg (fun t => readY y₀ q + (-b) • t) hFiber)
      exact (congrArg ((S.weight q)⁻¹ • ·) hSame).trans
        (weight_subtract (S.weight q)⁻¹ b (readY y₀ q) (ΔA cR q))
    have hLocal : read0 force z = read0 shifted z := by
      have hLocalRead := AdjointTensorChartReadout.localReadout_full_value E J (p := 0)
        g a (stdOrthonormalBasis ℝ ad)
      refine (congrFun (congrFun hLocalRead force) z).trans
        (Eq.trans ?_ (congrFun (congrFun hLocalRead shifted) z).symm)
      rw [show force (c.symm z) = shifted (c.symm z) from hPoint]
    have hLin : read0 shifted z = read0 unweight z - b • read0 cartForce z := by
      have hsub := congrFun (read0.map_sub unweight (b • cartForce)) z
      have hsmul := congrFun (read0.map_smul b cartForce) z
      exact hsub.trans (congrArg (fun t : W₀ => read0 unweight z - t) hsmul)
    change R (read0 force z) = _
    rw [hLocal, hLin, map_sub, map_smul]
  have hSread : (fun x : V => source [] x) =ᵐ[flat] (fun x => R (read0 force (coord x))) := by
    filter_upwards [Lp.coeFn_sub (target []) (b • cart []), Lp.coeFn_smul b (cart []),
      hTread, hCread, hShift] with x hsub hs htx hcx hx
    exact hsub.trans ((congrArg₂ (· - ·) htx (hs.trans (congrArg (b • ·) hcx))).trans hx.symm)
  run_tac liftM (recordBoundary "SAME_SHIFTED_PHYSICAL_F_B_ZERO_SLOT")
  refine ⟨target, source, ht, hs, hTread, fun _ => rfl, hSread, ?_, ?_⟩
  · intro w hwm
    have hTarget : ‖target w‖ ≤ A * (N * D * ‖y‖) := by
      apply (hMoveBound (rotate y) w hwm).trans
      apply mul_le_mul_of_nonneg_left _ hA.le
      calc
        _ ≤ ∑ i : Fin w.length → Fin 4, D * ‖y‖ :=
          Finset.sum_le_sum fun i _ => hRotBound y (List.ofFn i) (by simpa only [List.length_ofFn])
        _ = (Fintype.card (Fin w.length → Fin 4) : ℝ) * (D * ‖y‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * (D * ‖y‖) :=
          mul_le_mul_of_nonneg_right (hNbound w hwm) (mul_nonneg hD.le (norm_nonneg _))
        _ = _ := (mul_assoc N D ‖y‖).symm
    have hBound := norm_sub_le (target w) (b • cart w)
    rw [norm_smul, Real.norm_eq_abs] at hBound
    exact hBound.trans (shift_bound hA.le (mul_nonneg hN.le hD.le) hM.le
      (norm_nonneg _) (abs_nonneg _) hTarget (hMbound w hwm))
  · intro fB hFB
    exact hSread.trans ((hAC.ae_eq hFB).symm)

run_cmd recordBoundary "SAME_PHYSICAL_SOURCE_AND_UNIFORM_JET_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularInverseHasItsSameShiftedHighSource
