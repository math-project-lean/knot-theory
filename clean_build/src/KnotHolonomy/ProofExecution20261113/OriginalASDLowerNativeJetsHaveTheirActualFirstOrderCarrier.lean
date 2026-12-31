import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLowerNativeJetsHaveTheirActualFirstOrderCarrier
universe u

def ExpectedWholeB2270 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun p k => ASDDomains.OrbifoldCore E J S.atlas g μ A D p k;
  let jet := fun p k (b : Core p k) => ASDDomains.jetMap E J S.atlas g μ A D p k b;
  let rank := CovariantSobolev.tensorRank;
  let rankEq : ∀ p j i : ℕ, rank (rank p j) i = rank p (j+i) := by
    intro p j i
    induction i with
    | zero => rfl
    | succ i ih => simpa only [rank, CovariantSobolev.tensorRank, Nat.add_succ] using congrArg (fun n => n+1) ih;
  S.GeometryConditions →
  ∀ (p k j : ℕ) (hj : j < k),
    ∃ shift : X p k →L[ℝ] X (rank p j) 1,
      ‖shift‖ ≤ (2 : ℝ) ∧
      (∀ (x : X p k) (i : Fin 2),
        let t : Fin (k+1) := ⟨j+i.val, by omega⟩;
        ∀ᵐ q ∂μ, ∀ (w : Fin (rank (rank p j) i.val) → Fin 4)
            (c : Fin ASDDomains.coefficientDimension),
          ((shift x).val i q) (w,c) =
            (x.val t q) (fun l => w (Fin.cast (rankEq p j i.val).symm l),c)) ∧
      ∀ (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ T : Core (rank p j) 1,
          T.val.val = AdjointHigherCovariantJets.smoothJetTensor E J g A D b.val.val b.val.property.1 j ∧
          (shift x).val = jet (rank p j) 1 T

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

set_option linter.style.haveILetI false in
/-- The two neighboring slots of the same native jet are the first-order
jet of its corresponding original covariant derivative on the core. -/
theorem the_original_asd_lower_native_jets_have_their_actual_first_order_carrier :
    ExpectedWholeB2270.{u} := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ X Core jet rank rankEq hGeom p k j hj
  let I (a b : ℕ) := CovariantSobolev.JetIndex
    (n := 4) (r := ASDDomains.coefficientDimension) a b
  let V (a b : ℕ) := CovariantSobolev.JetValue
    (n := 4) (r := ASDDomains.coefficientDimension) a b
  let t (i : Fin 2) : Fin (k+1) := ⟨j+i.val, by omega⟩
  let indexShift (i : Fin 2) : I p (t i).val ≃ I (rank p j) i.val :=
    Equiv.prodCongr
      (Equiv.arrowCongr (finCongr (rankEq p j i.val).symm) (Equiv.refl (Fin 4)))
      (Equiv.refl (Fin ASDDomains.coefficientDimension))
  let coordinateShift (i : Fin 2) : V p (t i).val ≃ₗᵢ[ℝ] V (rank p j) i.val :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (indexShift i)
  have hCoordinate (i : Fin 2) (z : V p (t i).val) (d : I (rank p j) i.val) :
      coordinateShift i z d = z (fun l => d.1 (Fin.cast (rankEq p j i.val).symm l), d.2) := rfl
  let coordinateL (i : Fin 2) : V p (t i).val →L[ℝ] V (rank p j) i.val :=
    (coordinateShift i).toContinuousLinearEquiv.toContinuousLinearMap
  let sourceSlot (l : Fin (k+1)) : Type := Lp (V p l.val) 2 μ
  let targetSlot (i : Fin 2) : Type := Lp (V (rank p j) i.val) 2 μ
  let liftSlot (i : Fin 2) : sourceSlot (t i) →L[ℝ] targetSlot i :=
    (coordinateL i).compLpL 2 μ
  let projectSlot (i : Fin 2) : PiLp 2 sourceSlot →L[ℝ] sourceSlot (t i) :=
    PiLp.proj (𝕜 := ℝ) 2 sourceSlot (t i)
  let row (i : Fin 2) : PiLp 2 sourceSlot →L[ℝ] targetSlot i :=
    (liftSlot i).comp (projectSlot i)
  let rows : PiLp 2 sourceSlot →L[ℝ] (∀ i : Fin 2, targetSlot i) :=
    ContinuousLinearMap.pi row
  let pack : (∀ i : Fin 2, targetSlot i) →L[ℝ] PiLp 2 targetSlot :=
    (PiLp.continuousLinearEquiv 2 ℝ targetSlot).symm.toContinuousLinearMap
  let ambient : ASDDomains.JetSpace μ p k →L[ℝ] ASDDomains.JetSpace μ (rank p j) 1 :=
    pack.comp rows
  have hSlot (x : ASDDomains.JetSpace μ p k) (i : Fin 2) :
      ambient x i = (coordinateL i).compLpL 2 μ (x (t i)) := rfl
  have hRead (x : ASDDomains.JetSpace μ p k) (i : Fin 2) :
      (fun q => ambient x i q) =ᵐ[μ] fun q => coordinateShift i (x (t i) q) := by
    change (fun q => (coordinateL i).compLpL 2 μ (x (t i)) q) =ᵐ[μ] _
    exact (coordinateL i).coeFn_compLpL (x (t i))
  have hCoordinateNorm (i : Fin 2) : ‖coordinateL i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖coordinateShift i z‖ ≤ 1 * ‖z‖
    rw [(coordinateShift i).norm_map, one_mul]
  have hSlotNorm (x : ASDDomains.JetSpace μ p k) (i : Fin 2) :
      ‖ambient x i‖ ≤ ‖x‖ := by
    rw [hSlot]
    calc
      _ ≤ ‖(coordinateL i).compLpL 2 μ‖ * ‖x (t i)‖ :=
        ((coordinateL i).compLpL 2 μ).le_opNorm _
      _ ≤ 1 * ‖x (t i)‖ := mul_le_mul_of_nonneg_right
        (((coordinateL i).norm_compLpL_le).trans (hCoordinateNorm i)) (norm_nonneg _)
      _ ≤ ‖x‖ := by simpa only [one_mul] using PiLp.norm_apply_le x (t i)
  have hAmbientNorm (x : ASDDomains.JetSpace μ p k) :
      ‖ambient x‖ ≤ (2 : ℝ) * ‖x‖ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) (norm_nonneg _), ?_⟩
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hSlotNorm x 0) 2
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hSlotNorm x 1) 2
    exact (add_le_add h₀ h₁).trans (by nlinarith [sq_nonneg ‖x‖])
  let W (a : ℕ) (T : ASDAdjoint.CovariantTensor E a) (n : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
      (fun _ => 1) T n
  have hCore (b : Core p k) :
      ∃ T : Core (rank p j) 1,
        T.val.val = AdjointHigherCovariantJets.smoothJetTensor E J g A D
          b.val.val b.val.property.1 j ∧ ambient (jet p k b) = jet (rank p j) 1 T := by
    let T := AdjointHigherCovariantJets.smoothJetTensor E J g A D b.val.val b.val.property.1 j
    have hNested :=
      OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
        S hGeom p b.val.val b.val.property.1 b.property j
    have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D b.val.val b.val.property.1 j
    have hJet (i : Fin 2) (q : P) :
        coordinateShift i (W p b.val.val (t i).val q) = W (rank p j) T i.val q := by
      apply PiLp.ext
      intro d
      rw [hCoordinate]
      exact (hNested.2 i.val q d).symm
    have hLp (i : Fin 2) : MemLp (W (rank p j) T i.val) 2 μ := by
      have h := (b.val.property.2 (t i)).continuousLinearMap_comp (coordinateL i)
      exact (memLp_congr_ae (Eventually.of_forall (hJet i))).mp h
    let c : Core (rank p j) 1 := ⟨⟨T, hSmooth, hLp⟩, hNested.1⟩
    refine ⟨c, rfl, ?_⟩
    apply PiLp.ext
    intro i
    apply Lp.ext
    have hb : (fun q => (jet p k b) (t i) q) =ᵐ[μ] W p b.val.val (t i).val :=
      (b.val.property.2 (t i)).coeFn_toLp
    have hc : (fun q => (jet (rank p j) 1 c) i q) =ᵐ[μ] W (rank p j) T i.val :=
      (c.val.property.2 i).coeFn_toLp
    filter_upwards [hRead (jet p k b) i, hb, hc] with q hL hbq hcq
    exact hL.trans ((congrArg (coordinateShift i) hbq).trans ((hJet i q).trans hcq.symm))
  have hCarrier (a n : ℕ) :
      (X a n : Set (ASDDomains.JetSpace μ a n)) = closure (Set.range (jet a n)) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S a n
  have hTargetClosed : IsClosed (X (rank p j) 1 : Set (ASDDomains.JetSpace μ (rank p j) 1)) := by
    rw [hCarrier]
    exact isClosed_closure
  have hCoreImage : Set.range (jet p k) ⊆ ambient ⁻¹' (X (rank p j) 1 : Set _) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨T, _, hT⟩ := hCore b
    change ambient (jet p k b) ∈ (X (rank p j) 1 : Set _)
    rw [hT, hCarrier]
    exact subset_closure (Set.mem_range_self T)
  have hImage (x : X p k) : ambient x.val ∈ X (rank p j) 1 := by
    have hx : x.val ∈ closure (Set.range (jet p k)) := (hCarrier p k) ▸ x.property
    exact (closure_minimal hCoreImage (hTargetClosed.preimage ambient.continuous)) hx
  let shift : X p k →L[ℝ] X (rank p j) 1 :=
    (ambient.comp (X p k).subtypeL).codRestrict (X (rank p j) 1) hImage
  refine ⟨shift, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound shift (by norm_num) (fun x => hAmbientNorm x.val)
  · intro x i ti
    filter_upwards [hRead x.val i] with q hq
    intro w c
    change ambient x.val i q (w,c) =
      x.val (t i) q (fun l => w (Fin.cast (rankEq p j i.val).symm l),c)
    exact (congrArg (fun z : V (rank p j) i.val => z (w,c)) hq).trans
      (hCoordinate i (x.val (t i) q) (w,c))
  · intro b x hx
    obtain ⟨T, hT, hjet⟩ := hCore b
    refine ⟨T, hT, ?_⟩
    change ambient x.val = jet (rank p j) 1 T
    exact (congrArg ambient hx).trans hjet

end KnotHolonomy.ProofExecution20261113.OriginalASDLowerNativeJetsHaveTheirActualFirstOrderCarrier
