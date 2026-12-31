import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianExtendsToEveryCompletedScalarDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
universe u

open private slotsMap slotsMap_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots

private abbrev tensorRank := CovariantSobolev.tensorRank
private abbrev CoeffIndex (r p j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) p j
private abbrev Coeff (r p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p j
private abbrev MeasuredJet {P : Type*} [MeasurableSpace P] (μ : Measure P) (r p k : ℕ) :=
  CovariantSobolev.JetL2 (n := 4) (r := r) μ p k

private theorem orderRankShift (p j : ℕ) : tensorRank p (j+1) = tensorRank (p+1) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun n : ℕ => n+1) ih

private def gradientIndex (r p j : ℕ) : CoeffIndex r (p+1) j ↪ CoeffIndex r p (j+1) where
  toFun a := ((fun z => a.1 (Fin.cast (orderRankShift p j) z)), a.2)
  inj' := by
    intro a b h
    refine Prod.ext ?_ (congrArg (fun c : CoeffIndex r p (j+1) => c.2) h)
    funext t
    let v := Fin.cast (orderRankShift p j).symm t
    have ht := congrArg (fun c : CoeffIndex r p (j+1) => c.1 v) h
    have hv : Fin.cast (orderRankShift p j) v = t := Fin.ext rfl
    change a.1 (Fin.cast (orderRankShift p j) v) = b.1 (Fin.cast (orderRankShift p j) v) at ht
    simpa only [hv] using ht

private abbrev appendDirections {n : ℕ} (a : Fin n → Fin 4) (i : Fin 4) :
    Fin (n+2) → Fin 4 :=
  Fin.addCases (m := n) (n := 2) a (fun _ => i)

private def diagonalIndex (r j : ℕ) (i : Fin 4) : CoeffIndex r 0 j ↪ CoeffIndex r 1 (j+1) where
  toFun a := ((fun z => appendDirections a.1 i (Fin.cast (orderRankShift 0 (j+1)).symm z)), a.2)
  inj' := by
    intro a b h
    refine Prod.ext ?_ (congrArg (fun c : CoeffIndex r 1 (j+1) => c.2) h)
    funext t
    let v := Fin.cast (orderRankShift 0 (j+1)) (Fin.castAdd 2 t)
    have hv : Fin.cast (orderRankShift 0 (j+1)).symm v = Fin.castAdd 2 t := Fin.ext rfl
    have ht := congrArg (fun c : CoeffIndex r 1 (j+1) => c.1 v) h
    change appendDirections a.1 i (Fin.cast (orderRankShift 0 (j+1)).symm v) =
      appendDirections b.1 i (Fin.cast (orderRankShift 0 (j+1)).symm v) at ht
    simpa only [hv, appendDirections, Fin.addCases_left] using ht

private theorem composed_index (r j : ℕ) (a : CoeffIndex r 0 j) (i : Fin 4) :
    gradientIndex r 0 (j+1) (diagonalIndex r j i a) =
      (Fin.addCases (m := tensorRank 0 j) (n := 2) a.1 (fun _ : Fin 2 => i), a.2) := by
  refine Prod.ext ?_ rfl
  funext z
  change appendDirections a.1 i
      (Fin.cast (orderRankShift 0 (j+1)).symm (Fin.cast (orderRankShift 0 (j+1)) z)) = _
  rw [show Fin.cast (orderRankShift 0 (j+1)).symm
    (Fin.cast (orderRankShift 0 (j+1)) z) = z from Fin.ext rfl]

private def selectCoefficients {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β) :
    EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
  slotsMap (B := fun _ : β => ℝ) (D := fun _ : α => ℝ)
    e (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 zero_le_one
      (fun _ => ContinuousLinearMap.norm_id_le)

private theorem selectCoefficients_norm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) : ‖selectCoefficients e‖ ≤ 1 :=
  slotsMap_norm (B := fun _ : β => ℝ) (D := fun _ : α => ℝ)
    e (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 zero_le_one
      (fun _ => ContinuousLinearMap.norm_id_le)

private abbrev gradientCoeff (r p j : ℕ) : Coeff r p (j+1) →L[ℝ] Coeff r (p+1) j :=
  selectCoefficients (gradientIndex r p j)

private def codiffCoeff (r j : ℕ) : Coeff r 1 (j+1) →L[ℝ] Coeff r 0 j :=
  -(∑ i : Fin 4, selectCoefficients (diagonalIndex r j i))

private theorem codiffCoeff_apply (r j : ℕ) (x : Coeff r 1 (j+1)) (a : CoeffIndex r 0 j) :
    codiffCoeff r j x a = -(∑ i : Fin 4, x (diagonalIndex r j i a)) := by
  let read : Coeff r 0 j →L[ℝ] ℝ := PiLp.proj _ _ a
  change read ((-(∑ i : Fin 4, selectCoefficients (diagonalIndex r j i))) x) = _
  have hRead (i : Fin 4) : read (selectCoefficients (diagonalIndex r j i) x) =
      x (diagonalIndex r j i a) := rfl
  simp only [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum, hRead]

private theorem codiffCoeff_norm (r j : ℕ) : ‖codiffCoeff r j‖ ≤ 4 := calc
  ‖codiffCoeff r j‖ = ‖∑ i : Fin 4, selectCoefficients (diagonalIndex r j i)‖ := norm_neg _
  _ ≤ ∑ i : Fin 4, ‖selectCoefficients (diagonalIndex r j i)‖ := norm_sum_le _ _
  _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun i _ => selectCoefficients_norm _)
  _ = 4 := by simp

private def nextIndex (k : ℕ) : Fin (k+1) ↪ Fin (k+1+1) where
  toFun j := ⟨j.val + 1, by omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private def measuredStep {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r p q k : ℕ) (M : ∀ j, Coeff r p (j+1) →L[ℝ] Coeff r q j)
    (bound : ℝ) (hbound : 0 ≤ bound) (hM : ∀ j, ‖M j‖ ≤ bound) :
    MeasuredJet μ r p (k+1) →L[ℝ] MeasuredJet μ r q k :=
  slotsMap
    (B := fun j : Fin (k+1+1) => Lp (Coeff r p j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (Coeff r q j.val) 2 μ)
    (nextIndex k) (fun j => (M j.val).compLpL 2 μ) bound hbound
      (fun j => ((M j.val).norm_compLpL_le (p := 2) (μ := μ)).trans (hM _))

private theorem measuredStep_norm {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r p q k : ℕ) (M : ∀ j, Coeff r p (j+1) →L[ℝ] Coeff r q j)
    (bound : ℝ) (hbound : 0 ≤ bound) (hM : ∀ j, ‖M j‖ ≤ bound) :
    ‖measuredStep μ r p q k M bound hbound hM‖ ≤ bound :=
  slotsMap_norm
    (B := fun j : Fin (k+1+1) => Lp (Coeff r p j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (Coeff r q j.val) 2 μ)
    (nextIndex k) (fun j => (M j.val).compLpL 2 μ) bound hbound
      (fun j => ((M j.val).norm_compLpL_le (p := 2) (μ := μ)).trans (hM _))

private theorem measuredStep_read {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r p q k : ℕ) (M : ∀ j, Coeff r p (j+1) →L[ℝ] Coeff r q j)
    (bound : ℝ) (hbound : 0 ≤ bound) (hM : ∀ j, ‖M j‖ ≤ bound)
    (x : MeasuredJet μ r p (k+1)) (j : Fin (k+1)) :
    (fun z : P => (measuredStep μ r p q k M bound hbound hM x).ofLp j z) =ᵐ[μ]
      fun z => M j.val (x.ofLp (nextIndex k j) z) :=
  (M j.val).coeFn_compLpL (x.ofLp (nextIndex k j))

private theorem maps_core_closure {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {CA CB : Type*}
    {X : Submodule ℝ A} {Y : Submodule ℝ B} (T : A →L[ℝ] B) (a : CA → A) (b : CB → B)
    (hX : (X : Set A) = closure (range a)) (hY : (Y : Set B) = closure (range b))
    (hCore : ∀ c, ∃ d, T (a c) = b d) (x : X) : T x.val ∈ Y := by
  have hx : x.val ∈ closure (range a) := hX ▸ x.property
  change T x.val ∈ (Y : Set B)
  rw [hY]
  change x.val ∈ T ⁻¹' closure (range b)
  have h : range a ⊆ T ⁻¹' closure (range b) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := hCore c
    change T (a c) ∈ closure (range b)
    rw [hd]
    exact subset_closure (mem_range_self d)
  exact closure_minimal h (isClosed_closure.preimage T.continuous) hx

open private tail_append head_append update_append_left update_append_right evaluate_append
  lastSlots lastSlots_apply trace_frame_change skew_trace_slots negative_trace_balance from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem smooth_native_first_and_codiff :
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
  S.GeometryConditions →
    let ad := ASDAdjoint.AdjointModel;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Smooth := fun (p : ℕ) (a : Tensor p) => CovariantSobolev.SmoothTensor ad a;
    let Orb := fun (p : ℕ) (a : Tensor p) => ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a;
    let value := fun (p : ℕ) (a : Tensor p) (j : ℕ) =>
      CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j;
    let first := fun (p : ℕ) (a : Tensor p) (ha : Smooth p a) =>
      fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
    let trace := originalScalarMetricTrace E g;
    (∀ (p : ℕ) (a : Tensor p) (ha : Smooth p a),
      Smooth (p+1) (first p a ha) ∧
      (Orb p a → Orb (p+1) (first p a ha)) ∧
      ∀ (j : ℕ) (q : P) (i : CoeffIndex ASDDomains.coefficientDimension (p+1) j),
        value (p+1) (first p a ha) j q i =
          value p a (j+1) q (gradientIndex ASDDomains.coefficientDimension p j i)) ∧
    (∀ (a : Tensor 1) (ha : Smooth 1 a),
      Smooth 0 (trace (first 1 a ha)) ∧
      (Orb 1 a → Orb 0 (trace (first 1 a ha))) ∧
      ∀ (j : ℕ) (q : P) (i : CoeffIndex ASDDomains.coefficientDimension 0 j),
        value 0 (trace (first 1 a ha)) j q i = -(∑ l : Fin 4,
          value 1 a (j+1) q (diagonalIndex ASDDomains.coefficientDimension j l i))) := by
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
  intro E J g Aref Dref _μ hGeom ad Tensor Smooth Orb value first trace
  let castTensor {p q : ℕ} (h : p = q) (a : Tensor p) : Tensor q :=
    cast (congrArg Tensor h) a
  have cast_smooth {p q : ℕ} (h : p = q) (a : Tensor p) (ha : Smooth p a) :
      Smooth q (castTensor h a) := by
    subst q
    exact ha
  have cast_eval {p q : ℕ} (h : p = q) (a : Tensor p) (x : P)
      (v : Fin q → TangentSpace (𝓡 4) x) :
      castTensor h a x v = a x (fun j => v (Fin.cast h j)) := by
    subst q
    rfl
  have cast_first {p q : ℕ} (h : p = q) (a : Tensor p) (ha : Smooth p a)
      (hb : Smooth q (castTensor h a)) :
      castTensor (congrArg (fun n : ℕ => n+1) h) (first p a ha) =
        first q (castTensor h a) hb := by
    subst q
    rfl
  have first_congr {p : ℕ} {a b : Tensor p} (h : a = b)
      (ha : Smooth p a) (hb : Smooth p b) :
      first p a ha = first p b hb := by
    subst b
    rfl
  let tower {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) : Tensor (tensorRank p j) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha j
  have tower_smooth {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) :
      Smooth (tensorRank p j) (tower a ha j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha j
  have tower_succ {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) :
      tower a ha (j+1) = first (tensorRank p j) (tower a ha j) (tower_smooth a ha j) :=
    AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref a ha j
  have first_smooth (p : ℕ) (a : Tensor p) (ha : Smooth p a) :
      Smooth (p+1) (first p a ha) :=
    AdjointFirstTensorSmooth.firstTensor_smooth E J g Dref.val a ha
      (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Aref Dref)
  have first_orb (p : ℕ) (a : Tensor p) (ha : Smooth p a) (ho : Orb p a) :
      Orb (p+1) (first p a ha) := by
    intro s
    obtain ⟨F, hF, hRead, _⟩ := ho s
    obtain ⟨B, gc, _, _, hFamily⟩ :=
      same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨hSmooth, hPoint⟩ := hFamily p a ha F hF hRead
    exact original_smooth_native_tensor_lift_is_orbifold E (S.atlas.charts s) (p+1)
      (first p a ha) (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) 1)
      (hSmooth 1) (hPoint 1)
  have trace_smooth (t : Tensor 2) (ht : Smooth 2 t) : Smooth 0 (trace t) := by
    apply original_scalar_smooth_tensor_of_section E J (trace t)
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (fun p => (⟨p, trace t p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
    intro q
    let U := (extChartAt (𝓡 4) q).source
    have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 4) q
    have hq : q ∈ U := mem_extChartAt_source (I := 𝓡 4) q
    let f (i : Fin 4) (p : P) : ASDAdjoint.Fiber E p :=
      t p (fun _ : Fin 2 => LocalMetricFrame.frameField g q i p)
    have hF (i : Fin 4) := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J t ht U hU
      (fun _ : Fin 2 => LocalMetricFrame.frameField g q i)
      (fun _ => LocalMetricFrame.frameField_contMDiffOn g q i)
    have hSum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun p => (⟨p, ∑ i : Fin 4, f i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
      ContMDiffOn.sum_section (fun i _ => hF i)
    have hValue (p : P) (hp : p ∈ U) : trace t p 0 = -(∑ i : Fin 4, f i p) := by
      change -(∑ i : Fin 4, t p ![CovariantSobolev.metricFrame g p i,
        CovariantSobolev.metricFrame g p i]) = _
      have hPair (v : TangentSpace (𝓡 4) p) : ![v,v] = (fun _ : Fin 2 => v) := by
        funext i
        fin_cases i <;> rfl
      rw [original_metric_trace_equals_smooth_local_frame g q p hp (t p)]
      simp only [f, hPair]
    have hOut : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun p => (⟨p, trace t p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
      hSum.neg_section.congr (fun p hp => congrArg
        (fun y => (⟨p,y⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (hValue p hp))
    exact hOut.contMDiffAt (hU.mem_nhds hq)
  have first_shift (p : ℕ) (a : Tensor p) (ha : Smooth p a) (j : ℕ) :
      castTensor (orderRankShift p j) (tower a ha (j+1)) =
        tower (first p a ha) (first_smooth p a ha) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [tower_succ a ha (j+1), tower_succ (first p a ha) (first_smooth p a ha) j]
      exact (cast_first (orderRankShift p j) (tower a ha (j+1))
        (tower_smooth a ha (j+1))
        (cast_smooth (orderRankShift p j) (tower a ha (j+1)) (tower_smooth a ha (j+1)))).trans
          (first_congr ih _ _)
  constructor
  · intro p a ha
    refine ⟨first_smooth p a ha, first_orb p a ha, ?_⟩
    intro j q i
    let v := fun l : Fin (tensorRank (p+1) j) => CovariantSobolev.metricFrame g q (i.1 l)
    let h := orderRankShift p j
    have hLeft := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref
      (first p a ha) (first_smooth p a ha) j q
    have hRight := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref a ha (j+1) q
    have hJet : CovariantSobolev.jetAt ad g Dref.val (first p a ha) j q v =
        CovariantSobolev.jetAt ad g Dref.val a (j+1) q (fun l => v (Fin.cast h l)) := calc
      _ = tower (first p a ha) (first_smooth p a ha) j q v := (congrFun hLeft v).symm
      _ = castTensor h (tower a ha (j+1)) q v :=
        congrArg (fun t : Tensor (tensorRank (p+1) j) => t q v) (first_shift p a ha j).symm
      _ = tower a ha (j+1) q (fun l => v (Fin.cast h l)) := cast_eval h _ q v
      _ = _ := congrFun hRight _
    simp only [value, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    exact congrArg (fun y => CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis
      q y i.2) hJet
  · intro a ha
    let t := first 1 a ha
    let c := trace t
    have hc : Smooth 0 c := trace_smooth t (first_smooth 1 a ha)
    refine ⟨hc, ?_, ?_⟩
    · intro ho
      exact same_original_raw_scalar_metric_trace_orbifold S hGeom t (first_orb 1 a ha ho)
    let rank := tensorRank 0
    let T (j : ℕ) : Tensor (rank (j+2)) :=
      castTensor (orderRankShift 0 (j+1)).symm (tower a ha (j+1))
    let L (j : ℕ) : Tensor (rank j) := tower c hc j
    have hT (j : ℕ) : Smooth (rank (j+2)) (T j) :=
      cast_smooth (orderRankShift 0 (j+1)).symm (tower a ha (j+1)) (tower_smooth a ha (j+1))
    have hL (j : ℕ) : Smooth (rank j) (L j) := tower_smooth c hc j
    have hTstep (j : ℕ) :
        T (j+1) = first (rank (j+2)) (T j) (hT j) := by
      change castTensor (orderRankShift 0 (j+1+1)).symm (tower a ha (j+1+1)) = _
      rw [tower_succ a ha (j+1)]
      exact cast_first (orderRankShift 0 (j+1)).symm (tower a ha (j+1))
        (tower_smooth a ha (j+1)) (hT j)
    let field := CovariantSobolev.VectorField (n := 4) (M := P)
    have derivativeStep (j : ℕ) (q : P) (X : Fin (rank (j+2) + 1) → field)
        (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
        T (j+1) q (fun i => X i q) =
          CovariantSobolev.covariantStep ad g Dref.val (rank (j+2))
            (fun Z p => T j p (fun i => Z i p)) X q := by
      rw [hTstep j]
      exact (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (T j) (hT j) q X hX).symm
    have deltaStep (j : ℕ) (q : P) (X : Fin (rank j + 1) → field)
        (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
        L (j+1) q (fun i => X i q) =
          CovariantSobolev.covariantStep ad g Dref.val (rank j)
            (fun Z p => L j p (fun i => Z i p)) X q := by
      change tower c hc (j+1) q (fun i => X i q) = _
      rw [tower_succ c hc j]
      exact (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (L j) (hL j) q X hX).symm
    have htrace (j : ℕ) : ∀ (q : P) (v : Fin (rank j) → TangentSpace (𝓡 4) q),
        L j q v = -(∑ i : Fin 4, T j q
          (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) := by
      induction j with
      | zero =>
        intro q v
        change -(∑ i : Fin 4, t q ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) =
          -(∑ i : Fin 4, t q (Fin.append (m := 0) (n := 2) v
            (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (t q)
        funext l
        fin_cases l <;> rfl
      | succ j ih =>
        intro q v
        let k := rank j
        let X : Fin (k+1) → field := fun i => FiberBundle.extend (Model 4) (v i)
        have hXs (i : Fin (k+1)) := FiberBundle.exists_contMDiffOn_extend
          (I := 𝓡 4) (k := ∞) (Model 4) (v i)
        choose s hs hXs using hXs
        let C := (extChartAt (𝓡 4) q).source
        have hCn : C ∈ 𝓝 q :=
          (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source q)
        have hSn : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
        obtain ⟨U,hUsub,hU,hqU⟩ := mem_nhds_iff.mp (inter_mem hCn hSn)
        have hUC : U ⊆ C := fun p hp => (hUsub hp).1
        have hX (i : Fin (k+1)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) U :=
          (hXs i).mono (fun p hp => Set.mem_iInter.mp (hUsub hp).2 i)
        have hXm (i : Fin (k+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q :=
          ((hX i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        have hXq : (fun i : Fin (k+1) => X i q) = v :=
          funext fun i => FiberBundle.extend_apply_self _ _
        let Y : Fin k → field := fun l => X l.succ
        let F : Fin 4 → field := LocalMetricFrame.frameField g q
        let pair : Fin 4 → Fin 2 → field := fun i _ => F i
        let full : Fin 4 → Fin (k+1+2) → field := fun i => Fin.append X (pair i)
        let vn := X 0 q
        have hY (l : Fin k) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,Y l p⟩ : TangentBundle (𝓡 4) P)) U := hX l.succ
        have hF (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) U :=
          (LocalMetricFrame.frameField_contMDiffOn g q i).mono hUC
        have hFm (i : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) q :=
          ((hF i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        have hFullM (i : Fin 4) (l : Fin (k+1+2)) :
            MDifferentiableAt (𝓡 4) (𝓡 4).tangent
              (fun p => (⟨p,full i l p⟩ : TangentBundle (𝓡 4) P)) q := by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) l
          · simpa only [full, Fin.append_left] using hXm j
          · simpa only [full, Fin.append_right, pair] using hFm i
        have hTail (i : Fin 4) :
            (fun l : Fin (k+2) => full i l.succ) = Fin.append Y (pair i) :=
          tail_append X (pair i)
        have hHead (i : Fin 4) : full i 0 = X 0 := head_append X (pair i)
        let σ : Fin 4 → (p : P) → ASDAdjoint.Fiber E p :=
          fun i p => T j p (fun l => Fin.append Y (pair i) l p)
        let τ : (p : P) → ASDAdjoint.Fiber E p := fun p => L j p (fun l => Y l p)
        have hσ (i : Fin 4) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (fun p => (⟨p,σ i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
          have hsmooth (l : Fin (k+2)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
              (fun p => (⟨p,Fin.append Y (pair i) l p⟩ : TangentBundle (𝓡 4) P)) U := by
            refine Fin.addCases (m := k) (n := 2) (fun m => ?_) (fun m => ?_) l
            · simpa only [Fin.append_left] using hY m
            · simpa only [Fin.append_right, pair] using hF i
          exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (T j) (hT j)
            U hU (Fin.append (m := k) (n := 2) Y (pair i)) hsmooth
        have hτ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (L j) (hL j) U hU Y hY
        have hsum (z : Finset (Fin 4)) : ContMDiffOn (𝓡 4)
            ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
            (fun p => (⟨p, (∑ i ∈ z, σ i) p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
          simp only [Finset.sum_apply]
          exact ContMDiffOn.sum_section (fun i hi => hσ i)
        have hlin (z : Finset (Fin 4)) :
            Dref.val (∑ i ∈ z, σ i) q = ∑ i ∈ z, Dref.val (σ i) q := by
          induction z using Finset.induction_on with
          | empty =>
            simpa only [Finset.sum_empty] using Dref.val.isCovariantDerivativeOnUniv.zero (x := q)
          | insert i s hi ihs =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ihs]
            exact Dref.val.isCovariantDerivativeOnUniv.add
              (((hσ i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
              (((hsum s q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
        have htr (p : P) (hp : p ∈ U) (Z : Fin k → field) :
            L j p (fun l => Z l p) = -(∑ i : Fin 4,
              T j p (fun l => Fin.append Z (pair i) l p)) := by
          exact (ih p (fun l => Z l p)).trans (congrArg Neg.neg (calc
            _ = ∑ i : Fin 4, T j p (Fin.append (m := k) (n := 2) (fun l => Z l p)
                (fun _ : Fin 2 => F i p)) :=
              trace_frame_change (k := k) g q p (hUC hp) (T j p) (fun l => Z l p)
            _ = _ := Finset.sum_congr rfl (fun i hi =>
              congrArg (T j p) (evaluate_append (fun X : field => X p) Z (pair i)).symm)))
        have hτEq : ∀ᶠ p in 𝓝 q, τ p = (-(∑ i : Fin 4, σ i)) p := by
          filter_upwards [hU.mem_nhds hqU] with p hp
          simpa only [Pi.neg_apply, Finset.sum_apply, τ, σ] using htr p hp Y
        have hτD : Dref.val τ q vn = -(∑ i : Fin 4, Dref.val (σ i) q vn) := by
          have hsmooth := hsum Finset.univ
          have hneg := hsmooth.neg_section
          have hnegMd := ((hneg q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
          have hsMd := ((hsmooth q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
          rw [Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            (((hτ q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
            hnegMd Filter.univ_mem hτEq]
          have hNegLinear := Dref.val.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hsMd
          simp only [neg_smul, one_smul] at hNegLinear
          rw [hNegLinear, hlin]
          change (-1 : ℝ) • ((∑ i : Fin 4, Dref.val (σ i) q) vn) = _
          have hEval : (∑ i : Fin 4, Dref.val (σ i) q) vn =
              ∑ i : Fin 4, Dref.val (σ i) q vn := by
            apply _root_.sum_apply
          calc
            _ = (-1 : ℝ) • (∑ i : Fin 4, Dref.val (σ i) q vn) :=
              congrArg ((-1 : ℝ) • ·) hEval
            _ = _ := neg_one_smul ℝ _
        let DY : Fin k → field := fun l => CovariantSobolev.leviCivitaFormula g (Y l) (X 0)
        let DF : Fin 4 → field := fun i => CovariantSobolev.leviCivitaFormula g (F i) (X 0)
        let correction : Fin 4 → Fin k → ASDAdjoint.Fiber E q := fun i l =>
          T j q (fun m => Fin.append (Function.update Y l (DY l)) (pair i) m q)
        let endCorrection : Fin 4 → Fin 2 → ASDAdjoint.Fiber E q := fun i l =>
          T j q (fun m => Fin.append Y (Function.update (pair i) l (DF i)) m q)
        have hdelta :
            L (j+1) q v = -(∑ i : Fin 4, Dref.val (σ i) q vn) -
              ∑ l : Fin k, -(∑ i : Fin 4, correction i l) := by
          rw [← hXq]
          refine (deltaStep j q X hXm).trans ?_
          change Dref.val τ q vn -
            (∑ l : Fin k, L j q (fun m => Function.update Y l (DY l) m q)) = _
          rw [hτD]
          congr 1
          exact Finset.sum_congr rfl (fun l hl => htr q hqU (Function.update Y l (DY l)))
        have hlocal (i : Fin 4) :
            T (j+1) q (Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q)) =
              Dref.val (σ i) q vn -
                ((∑ l : Fin k, correction i l) + ∑ l : Fin 2, endCorrection i l) := by
          have hfullq : (fun l : Fin (k+1+2) => full i l q) =
              Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q) := by
            rw [← hXq]
            exact evaluate_append (fun X : field => X q) X (pair i)
          rw [← hfullq]
          change T (j+1) q (fun l : Fin (rank (j+2)+1) => full i l q) = _
          refine (derivativeStep j q (full i) (hFullM i)).trans ?_
          let tail : Fin (k+2) → field := fun l => full i l.succ
          change Dref.val (fun p => T j p (fun l => tail l p)) q (full i 0 q) -
            (∑ l : Fin (k+2), T j q (fun m =>
              Function.update tail l (CovariantSobolev.leviCivitaFormula g (tail l) (full i 0)) m q)) = _
          have ht : tail = Fin.append Y (pair i) := hTail i
          rw [ht, hHead i]
          change Dref.val (σ i) q vn - (∑ l : Fin (k+2), _) = _
          rw [Fin.sum_univ_add]
          congr 2
          · apply Finset.sum_congr rfl
            intro l hl
            simp only [Fin.append_left, update_append_left, correction, DY]
          · apply Finset.sum_congr rfl
            intro l hl
            simp only [Fin.append_right, update_append_right, endCorrection, pair, DF]
        let f := fun i : Fin 4 => F i q
        let df := fun i : Fin 4 => DF i q
        let c := fun i l : Fin 4 => g.tensor q (df i) (f l)
        have hdf (i : Fin 4) : df i = ∑ l, c i l • f l :=
          LocalMetricFrame.frameField_expansion g q q (hUC hqU) (df i)
        have hc (i l : Fin 4) : c i l + c l i = 0 := by
          have hpair : (fun p => g.tensor p (F i p) (F l p)) =ᶠ[𝓝 q]
              fun _ => if i = l then (1 : ℝ) else 0 := by
            filter_upwards [hU.mem_nhds hqU] with p hp
            exact LocalMetricFrame.frameField_pair g q p (hUC hp) i l
          have h0 : mvfderiv (𝓡 4) (fun p => g.tensor p (F i p) (F l p)) q vn = 0 := by
            unfold mvfderiv
            rw [hpair.mfderiv_eq]
            simp
          have h := LeviCivitaKoszul.metric_compatible g q (X 0) (F i) (F l)
            (hXm 0) (hFm i) (hFm l)
          change _ = c i l + g.tensor q (f i) (df l) at h
          rw [g.symmetric q (f i) (df l)] at h
          exact h.symm.trans h0
        have hCorr (i : Fin 4) (l : Fin 2) :
            endCorrection i l = lastSlots (T j q) (fun m => Y m q)
              (Function.update (fun _ => f i) l (df i)) := by
          refine Eq.trans ?_
            (lastSlots_apply (k := k) (T j q) (fun m => Y m q)
              (Function.update (fun _ => f i) l (df i))).symm
          have hup : (fun m : Fin 2 => Function.update (pair i) l (DF i) m q) =
              Function.update (fun _ => f i) l (df i) := by
            funext m
            by_cases hm : m = l
            · subst m
              simp [df]
            · simp [Function.update_of_ne hm, pair, f]
          exact congrArg (T j q) ((evaluate_append (fun Z : field => Z q)
            Y (Function.update (pair i) l (DF i))).trans
              (congrArg (Fin.append (fun m => Y m q)) hup))
        have hVan : (∑ i : Fin 4, ∑ l : Fin 2, endCorrection i l) = 0 := by
          simp_rw [hCorr, Fin.sum_univ_two]
          rw [Finset.sum_add_distrib]
          exact skew_trace_slots (lastSlots (T j q) (fun m => Y m q)).toMultilinearMap
            f df c hdf hc
        refine Eq.trans ?_ (congrArg Neg.neg
          (trace_frame_change (k := k+1) g q q (hUC hqU) (T (j+1) q) v)).symm
        exact hdelta.trans ((negative_trace_balance
          (fun i => Dref.val (σ i) q vn) correction endCorrection hVan).trans
            (congrArg Neg.neg (Finset.sum_congr rfl (fun i hi => (hlocal i).symm))))
    intro j q s
    let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
      ad q ASDDomains.coefficientBasis
    let v := fun i : Fin (rank j) => CovariantSobolev.metricFrame g q (s.1 i)
    let h := (orderRankShift 0 (j+1)).symm
    have hLo := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref c hc j q
    have hHi := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref a ha (j+1) q
    have hInput (w : Fin (rank (j+2)) → TangentSpace (𝓡 4) q) :
        T j q w = CovariantSobolev.jetAt ad g Dref.val a (j+1) q (fun l => w (Fin.cast h l)) :=
      (cast_eval h (tower a ha (j+1)) q w).trans (congrFun hHi _)
    simp only [value, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    change C (CovariantSobolev.jetAt ad g Dref.val c j q v) s.2 =
      -(∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val a (j+1) q
        (fun l => CovariantSobolev.metricFrame g q ((diagonalIndex ASDDomains.coefficientDimension j i s).1 l))) s.2)
    rw [← congrFun hLo v]
    change C (L j q v) s.2 = _
    rw [htrace, map_neg, map_sum]
    change -((∑ i : Fin 4, C (T j q
      (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))) s.2) = _
    congr 1
    let z (i : Fin 4) := C (T j q (Fin.append (m := rank j) (n := 2) v
      (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))
    calc
      ((∑ i : Fin 4, z i) : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) s.2 =
          ∑ i : Fin 4, z i s.2 :=
        map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) s.2) z Finset.univ
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change C (T j q (Fin.append (m := rank j) (n := 2) v
          (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) s.2 = _
        rw [hInput]
        apply congrArg (fun w => C (CovariantSobolev.jetAt ad g Dref.val a (j+1) q w) s.2)
        funext l
        exact (congrFun (evaluate_append (CovariantSobolev.metricFrame g q) s.1
          (fun _ : Fin 2 => i)) (Fin.cast h l)).symm

private def expectedType : Prop :=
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
  S.GeometryConditions →
    let ad := ASDAdjoint.AdjointModel;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let first := fun (p : ℕ) (a : Tensor p) (ha : CovariantSobolev.SmoothTensor ad a) =>
      fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
    let codiff := fun (a : Tensor 1) (ha : CovariantSobolev.SmoothTensor ad a) =>
      originalScalarMetricTrace E g (first 1 a ha);
    let Δ := scalarNativeDeltaCore E J g Aref Dref;
    let rankShift : ∀ p j : ℕ, CovariantSobolev.tensorRank p (j+1) = CovariantSobolev.tensorRank (p+1) j := (by
      intro p j
      induction j with
      | zero => rfl
      | succ j ih =>
          exact congrArg (fun n : ℕ => n+1) ih);
    let Idx := fun p j : ℕ =>
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p j;
    let nextSlot := fun (k : ℕ) (j : Fin (k+1)) => (⟨j.val+1, by omega⟩ : Fin (k+1+1));
    let liftIdx (p j : ℕ) (a : Idx (p+1) j) : Idx p (j+1) :=
      ((fun z => a.1 (Fin.cast (rankShift p j) z)), a.2);
    let traceIdx (j : ℕ) (a : Idx 0 j) (i : Fin 4) : Idx 1 (j+1) :=
      ((fun z => Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2) a.1
        (fun _ : Fin 2 => i) (Fin.cast (rankShift 0 (j+1)).symm z)), a.2);
    ∀ X : (p k : ℕ) → Submodule ℝ (Jet p k), (∀ p k, (X p k : Set (Jet p k)) = Native p k) →
      ∃ (D : ∀ p k : ℕ, X p (k+1) →L[ℝ] X (p+1) k)
        (dStar : ∀ k : ℕ, X 1 (k+1) →L[ℝ] X 0 k),
        (∀ p k, ‖D p k‖ ≤ 1) ∧ (∀ k, ‖dStar k‖ ≤ 4) ∧
        (∀ (p k : ℕ) (a : Core p (k+1)) (x : X p (k+1)), x.val = coreJet p (k+1) a →
          ∃ v : Core (p+1) k,
            v.val.val = first p a.val.val a.val.property.1 ∧ (D p k x).val = coreJet (p+1) k v) ∧
        (∀ (k : ℕ) (a : Core 1 (k+1)) (x : X 1 (k+1)), x.val = coreJet 1 (k+1) a →
          ∃ v : Core 0 k,
            v.val.val = codiff a.val.val a.val.property.1 ∧ (dStar k x).val = coreJet 0 k v) ∧
        (∀ (p k : ℕ) (x : X p (k+1)) (j : Fin (k+1)), ∀ᵐ q ∂μ,
          ∀ a : Idx (p+1) j.val,
          (D p k x).val.ofLp j q a = x.val.ofLp (nextSlot k j) q (liftIdx p j.val a)) ∧
        (∀ (k : ℕ) (x : X 1 (k+1)) (j : Fin (k+1)), ∀ᵐ q ∂μ,
          ∀ a : Idx 0 j.val,
          (dStar k x).val.ofLp j q a = -(∑ i : Fin 4,
            x.val.ofLp (nextSlot k j) q (traceIdx j.val a i))) ∧
        ∃ N : ∀ k : ℕ, X 0 (k+2) →L[ℝ] X 0 k,
          (∀ k, (dStar k).comp (D 0 (k+1)) = N k) ∧
          (∀ k, ‖N k‖ ≤ 4) ∧
          ∀ (k : ℕ) (a : Core 0 (k+2)) (x : X 0 (k+2)), x.val = coreJet 0 (k+2) a →
            ∃ v : Core 0 k, v.val.val = Δ a.val.val ∧ (N k x).val = coreJet 0 k v

set_option linter.style.haveILetI false in
theorem the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain :
    expectedType.{u} := by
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
  intro E J g Aref Dref μ hGeom ad Tensor Jet Native Core coreJet first codiff Δ
    rankShift Idx nextSlot liftIdx traceIdx X hX
  let r := ASDDomains.coefficientDimension
  let value (p : ℕ) (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j
  have hGradientCoeff (p j : ℕ) : ‖gradientCoeff r p j‖ ≤ 1 := selectCoefficients_norm _
  let grad (p k : ℕ) : Jet p (k+1) →L[ℝ] Jet (p+1) k :=
    measuredStep μ r p (p+1) k (gradientCoeff r p) 1 zero_le_one (hGradientCoeff p)
  let traceMap (k : ℕ) : Jet 1 (k+1) →L[ℝ] Jet 0 k :=
    measuredStep μ r 1 0 k (codiffCoeff r) 4 (by norm_num) (codiffCoeff_norm r)
  have hGradBound (p k : ℕ) : ‖grad p k‖ ≤ 1 :=
    measuredStep_norm μ r p (p+1) k (gradientCoeff r p) 1 zero_le_one (hGradientCoeff p)
  have hTraceBound (k : ℕ) : ‖traceMap k‖ ≤ 4 :=
    measuredStep_norm μ r 1 0 k (codiffCoeff r) 4 (by norm_num) (codiffCoeff_norm r)
  have hGradRead (p k : ℕ) (x : Jet p (k+1)) (j : Fin (k+1)) :
      (fun q : P => (grad p k x).ofLp j q) =ᵐ[μ]
        fun q => gradientCoeff r p j.val (x.ofLp (nextSlot k j) q) :=
    measuredStep_read μ r p (p+1) k (gradientCoeff r p) 1 zero_le_one (hGradientCoeff p) x j
  have hTraceRead (k : ℕ) (x : Jet 1 (k+1)) (j : Fin (k+1)) :
      (fun q : P => (traceMap k x).ofLp j q) =ᵐ[μ]
        fun q => codiffCoeff r j.val (x.ofLp (nextSlot k j) q) :=
    measuredStep_read μ r 1 0 k (codiffCoeff r) 4 (by norm_num) (codiffCoeff_norm r) x j
  have hCoreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q : P => (coreJet p k a).ofLp j q) =ᵐ[μ] value p a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have makeCore (p k : ℕ) (a : Tensor p)
      (hSmooth : CovariantSobolev.SmoothTensor ad a)
      (hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a)
      (w : Jet p k) (hRead : ∀ j : Fin (k+1), (fun q : P => w.ofLp j q) =ᵐ[μ] value p a j.val) :
      ∃ v : Core p k, v.val.val = a ∧ w = coreJet p k v := by
    have hIntegrable (j : Fin (k+1)) : MemLp (value p a j.val) 2 μ :=
      (memLp_congr_ae (hRead j)).mp (Lp.memLp (w.ofLp j))
    let v : Core p k := ⟨⟨a, hSmooth, hIntegrable⟩, hOrb⟩
    refine ⟨v, rfl, ?_⟩
    apply PiLp.ext
    intro j
    apply Lp.ext
    exact (hRead j).trans (hCoreRead p k v j).symm
  obtain ⟨hFirst, hCodiff⟩ := smooth_native_first_and_codiff S hGeom
  have hGradCore (p k : ℕ) (a : Core p (k+1)) :
      ∃ v : Core (p+1) k, v.val.val = first p a.val.val a.val.property.1 ∧
        grad p k (coreJet p (k+1) a) = coreJet (p+1) k v := by
    obtain ⟨hSmooth, hOrb, hPoint⟩ := hFirst p a.val.val a.val.property.1
    refine makeCore (p+1) k _ hSmooth (hOrb a.property) _ ?_
    intro j
    filter_upwards [hGradRead p k (coreJet p (k+1) a) j,
      hCoreRead p (k+1) a (nextSlot k j)] with q hRead hIn
    apply PiLp.ext
    intro i
    change (grad p k (coreJet p (k+1) a)).ofLp j q i =
      value (p+1) (first p a.val.val a.val.property.1) j.val q i
    change (grad p k (coreJet p (k+1) a)).ofLp j q =
      gradientCoeff r p j.val ((coreJet p (k+1) a).ofLp (nextSlot k j) q) at hRead
    change (coreJet p (k+1) a).ofLp (nextSlot k j) q = value p a.val.val (j.val+1) q at hIn
    rw [hRead, hIn]
    exact (hPoint j.val q i).symm
  have hTraceCore (k : ℕ) (a : Core 1 (k+1)) :
      ∃ v : Core 0 k, v.val.val = codiff a.val.val a.val.property.1 ∧
        traceMap k (coreJet 1 (k+1) a) = coreJet 0 k v := by
    obtain ⟨hSmooth, hOrb, hPoint⟩ := hCodiff a.val.val a.val.property.1
    refine makeCore 0 k _ hSmooth (hOrb a.property) _ ?_
    intro j
    filter_upwards [hTraceRead k (coreJet 1 (k+1) a) j,
      hCoreRead 1 (k+1) a (nextSlot k j)] with q hRead hIn
    apply PiLp.ext
    intro i
    change (traceMap k (coreJet 1 (k+1) a)).ofLp j q i =
      value 0 (codiff a.val.val a.val.property.1) j.val q i
    change (traceMap k (coreJet 1 (k+1) a)).ofLp j q =
      codiffCoeff r j.val ((coreJet 1 (k+1) a).ofLp (nextSlot k j) q) at hRead
    change (coreJet 1 (k+1) a).ofLp (nextSlot k j) q = value 1 a.val.val (j.val+1) q at hIn
    rw [hRead, hIn, codiffCoeff_apply]
    exact (hPoint j.val q i).symm
  have hGradMaps (p k : ℕ) (x : X p (k+1)) : grad p k x.val ∈ X (p+1) k :=
    maps_core_closure (grad p k) (coreJet p (k+1)) (coreJet (p+1) k)
      (hX p (k+1)) (hX (p+1) k) (fun a => by
        obtain ⟨v, _, hv⟩ := hGradCore p k a
        exact ⟨v,hv⟩) x
  have hTraceMaps (k : ℕ) (x : X 1 (k+1)) : traceMap k x.val ∈ X 0 k :=
    maps_core_closure (traceMap k) (coreJet 1 (k+1)) (coreJet 0 k)
      (hX 1 (k+1)) (hX 0 k) (fun a => by
        obtain ⟨v, _, hv⟩ := hTraceCore k a
        exact ⟨v,hv⟩) x
  let D (p k : ℕ) : X p (k+1) →L[ℝ] X (p+1) k :=
    ((grad p k).domRestrict (X p (k+1))).codRestrict (X (p+1) k) (hGradMaps p k)
  let dStar (k : ℕ) : X 1 (k+1) →L[ℝ] X 0 k :=
    ((traceMap k).domRestrict (X 1 (k+1))).codRestrict (X 0 k) (hTraceMaps k)
  have hD (p k : ℕ) : ‖D p k‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖grad p k x.val‖ ≤ 1 * ‖x.val‖
    exact ((grad p k).le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right (hGradBound p k) (norm_nonneg _))
  have hStar (k : ℕ) : ‖dStar k‖ ≤ 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖traceMap k x.val‖ ≤ 4 * ‖x.val‖
    exact ((traceMap k).le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right (hTraceBound k) (norm_nonneg _))
  have hDSlots (p k : ℕ) (x : X p (k+1)) (j : Fin (k+1)) : ∀ᵐ q ∂μ,
      ∀ a : Idx (p+1) j.val,
        (D p k x).val.ofLp j q a = x.val.ofLp (nextSlot k j) q (liftIdx p j.val a) := by
    filter_upwards [hGradRead p k x.val j] with q hq a
    change (grad p k x.val).ofLp j q a = _
    change (grad p k x.val).ofLp j q =
      gradientCoeff r p j.val (x.val.ofLp (nextSlot k j) q) at hq
    exact congrArg (fun z : Coeff r (p+1) j.val => z a) hq
  have hStarSlots (k : ℕ) (x : X 1 (k+1)) (j : Fin (k+1)) : ∀ᵐ q ∂μ,
      ∀ a : Idx 0 j.val,
        (dStar k x).val.ofLp j q a = -(∑ i : Fin 4,
          x.val.ofLp (nextSlot k j) q (traceIdx j.val a i)) := by
    filter_upwards [hTraceRead k x.val j] with q hq a
    change (traceMap k x.val).ofLp j q a = _
    change (traceMap k x.val).ofLp j q =
      codiffCoeff r j.val (x.val.ofLp (nextSlot k j) q) at hq
    exact (congrArg (fun z : Coeff r 0 j.val => z a) hq).trans
      (codiffCoeff_apply r j.val (x.val.ofLp (nextSlot k j) q) a)
  refine ⟨D, dStar, hD, hStar, ?_, ?_, hDSlots, hStarSlots, ?_⟩
  · intro p k a x hx
    obtain ⟨v, hv, hV⟩ := hGradCore p k a
    exact ⟨v, hv, (congrArg (grad p k) hx).trans hV⟩
  · intro k a x hx
    obtain ⟨v, hv, hV⟩ := hTraceCore k a
    exact ⟨v, hv, (congrArg (traceMap k) hx).trans hV⟩
  · obtain ⟨N,hN,hNCore,hNSlots⟩ :=
      OriginalASDNativeReferenceLaplacianExtendsToEveryCompletedScalarDomain.the_same_original_reference_laplacian_is_bounded_between_all_completed_native_scalar_domains
        S hGeom (X 0) (hX 0)
    refine ⟨N, ?_, hN, hNCore⟩
    intro k
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply PiLp.ext
    intro j
    apply Lp.ext
    filter_upwards [hStarSlots k (D 0 (k+1) x) j,
      hDSlots 0 (k+1) x (nextSlot k j), hNSlots k x j] with q hstar hgrad hn
    apply PiLp.ext
    intro a
    change (dStar k (D 0 (k+1) x)).val.ofLp j q a = (N k x).val.ofLp j q a
    rw [hstar a, hn a]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hgrad (traceIdx j.val a i)]
    change x.val.ofLp (nextSlot (k+1) (nextSlot k j)) q
        (gradientIndex r 0 (j.val+1) (diagonalIndex r j.val i a)) =
      x.val.ofLp (nextSlot (k+1) (nextSlot k j)) q
        (Fin.addCases (m := tensorRank 0 j.val) (n := 2) a.1 (fun _ : Fin 2 => i), a.2)
    rw [composed_index]

end KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
