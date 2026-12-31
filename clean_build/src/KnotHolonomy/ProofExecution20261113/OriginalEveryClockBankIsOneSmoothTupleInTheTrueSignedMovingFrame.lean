import KnotHolonomy.ProofExecution20261113.OriginalBothTheJointAndTheIndividualSlotHaveOneSmoothConjugationLaw
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000000
set_option maxRecDepth 75000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 4500
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open B2900ActualCommonArcPhysicalGeometry B2900ActualCommonArcTransport
open B2900ActualCommonArcDoubledMatrixSupport
open OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalSignedNativeTransportDuhamel
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open private actualNativeSU2_inverse_is_star from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private traceDualOfActualLieRead traceDualOfActualLieRead_reads_exactly
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalBothTheJointAndTheIndividualSlotHaveOneSmoothConjugationLaw OriginalNativeCompactJointBoundarySlotPrefixTransport
open private actualNativeInteriorTangentBank_contMDiffOn
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private nativeLocalRebasedDuhamelCLM actual_rebased_tuple_reads_the_same_common_transport
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
set_option maxHeartbeats 390000000
set_option maxRecDepth 95000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryClockBankIsOneSmoothTupleInTheTrueSignedMovingFrame

theorem one_smooth_reading_of_the_actual_transports_gives_every_conjugated_joint_or_single_bank :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ G : IntrinsicGenerator K,
    let I := Option (Fin G.arity)
    let slot := fun (u : I) => u.getD ⟨0,G.arity_pos⟩
    let bank := fun (A : SmoothConnection K) (u : I) =>
      Option.elim u (nativeCommonSeamPackedDirection ν G A) (nativeOriginalJointSlotPhysicalTraceBank ν G A)
    ∃ (Φ : I → (Fin G.arity → Matrix2) → Matrix2)
      (d : I → Fin 3 → ℝ × ℂ → ℝ),
      (∀ u, ContDiff ℝ ∞ (Φ u) ∧ (∀ Q, Φ u Q ∈ su2) ∧
        ∀ k, ContDiffOn ℝ ∞ (d u k) ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      ∀ δ : ℝ, 0 < δ → δ < G.tori.eta → δ ≤ 1/4 →
        ∀ (u : I) (x : ℝ × ℂ) (hz : ‖x.2‖ < 1),
          Option.elim u (|x.1| < δ) (fun _ => x.1 ∈ Ioo (0:ℝ) 1) →
          ∀ A : SmoothConnection K,
          let H := fun i => (intrinsicHolonomyTuple G A x.2 hz.le i : Matrix2)
          let U := nativeSlotSeamTransport G A x.2 hz.le δ (slot u) x.1
          U ∈ SU2 ∧
          ∀ (g : SU2) (k : Fin 3),
            let J := (g : Matrix2) * U
            (g : Matrix2) * bank A u x k * (g : Matrix2)ᴴ =
              d u k x • Φ u (fun i => J * H i * Jᴴ) := by
  intro K ν hν G
  let I := Option (Fin G.arity)
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let slot := fun (u : I) => u.getD j
  let mask := fun (u : I) (i : Fin G.arity) =>
    Option.elim u true (fun a => decide (i = a))
  let bank := fun (A : SmoothConnection K) (u : I) =>
    Option.elim u (nativeCommonSeamPackedDirection ν G A)
      (nativeOriginalJointSlotPhysicalTraceBank ν G A)
  let d := fun (u : I) (k : Fin 3) (x : ℝ × ℂ) =>
    let v := actualNativeInteriorTangentBank (nativeSlot G.tori (slot u)) x
    patchedConeCoframe K (ν : ℝ) 1 v.proj k v.2
  choose Φ hΦ using fun u : I =>
    every_selected_class_derivative_has_a_smooth_lie_reading_in_the_actual_moving_frame
      (nativeJointProfile G) (mask u)
  refine ⟨Φ,d,?_,?_⟩
  · intro u
    refine ⟨(hΦ u).1,(hΦ u).2.1,?_⟩
    intro k
    exact contMDiffOn_iff_contDiffOn.mp
      ((patchedConeCoframe_contMDiff K hν 1 k).comp_contMDiffOn
        (actualNativeInteriorTangentBank_contMDiffOn (nativeSlot G.tori (slot u))))
  intro δ hδ hη hsmall u x hz ht A
  let H := intrinsicHolonomyTuple G A x.2 hz.le
  let Q := fun i => (H i : Matrix2)
  let V := fun (v : I) => nativeSlotSeamTransport G A x.2 hz.le δ (slot v) x.1
  have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le,by linarith⟩
  have hu : V u ∈ SU2 := by
    cases u with
    | none =>
      exact (the_original_common_arc_has_its_actual_synchronized_signed_transport
        G A A x.2 hz.le δ hδ hη hsmall x.1 ht j j).2.2.2.2.2.1
    | some i =>
      change x.1 ∈ Ioo (0 : ℝ) 1 at ht
      have hs : x.1 ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      change nativeSlotSeamTransport G A x.2 hz.le δ i x.1 ∈ SU2
      unfold nativeSlotSeamTransport
      rw [actual_shift_back_path _ _ _ δ hδ' hs]
      exact nonflatMatrixTransport_mem_SU2 _ _ hs
  refine ⟨hu,?_⟩
  intro g k
  have hbank : bank A u x k = d u k x • Φ u (fun i => V u * Q i * (V u)ᴴ) := by
    cases u with
    | none =>
      let U := V none
      let w : SU2 := ⟨U,hu⟩
      let P := fun i => w * H i * w⁻¹
      have hp : (fun i => (P i : Matrix2)) = fun i => U * Q i * Uᴴ := by
        funext i
        change U * Q i * ((w⁻¹ : SU2) : Matrix2) = _
        rw [actualNativeSU2_inverse_is_star w]
        rfl
      have hr : nativeRebasedTuple G A x = fun i => U * Q i * Uᴴ :=
        actual_rebased_tuple_reads_the_same_common_transport G A x.2 hz.le δ
          hδ hη hsmall x.1 ht
      let L := nativeCommonPhysicalScalarDifferential G A x
      have he : traceDualOfActualLieRead L = Φ none (fun i => U * Q i * Uᴴ) := by
        have hid : ((1 : SU2) : Matrix2) = 1 := rfl
        have hread := ((hΦ none).2.2 P).2 1 L
        dsimp only at hread
        rw [hp] at hread
        simp only [hid,Matrix.conjTranspose_one,one_mul,mul_one] at hread
        apply hread
        intro Y _
        change fderiv ℝ (nativeJointProfile G).scalar (nativeRebasedTuple G A x)
          (fun i => -(nativeRebasedTuple G A x i * Y)) = _
        have hp' (i : Fin G.arity) : (P i : Matrix2) = U * Q i * Uᴴ := congrFun hp i
        simp only [hr,mask,Option.elim,ite_true,hp']
      exact congrArg (fun X : Matrix2 => d none k x • X) he
    | some i =>
      change x.1 ∈ Ioo (0 : ℝ) 1 at ht
      let U := V (some i)
      let w : SU2 := ⟨U,hu⟩
      let L := nativeActualJointSlotScalarDifferential G A i x
      have he : traceDualOfActualLieRead L = Φ (some i) (fun a => U * Q a * Uᴴ) := by
        apply ((hΦ (some i)).2.2 H).2 w L
        intro Y _
        have hp : nativePhysicalSlotPrefixEndpoint (nativeSlot G.tori i) A x = U :=
          the_actual_prefix_inside_the_unit_time_is_its_native_signed_slot_transport
            G A i x.2 hz.le δ x.1 hδ' ⟨ht.1.le,ht.2.le⟩
        have hL := nativeActualJointSlotScalarDifferential_apply G A i x Y
        dsimp only at hL
        rw [hp,the_actual_joint_prefix_tuple_at_one_is_its_original_unshifted_tuple G A x.2 hz.le] at hL
        refine hL.trans ?_
        apply congrArg (fderiv ℝ (nativeJointProfile G).scalar Q)
        funext a
        by_cases ha : a = i
        · subst a
          simp [mask,H,w]
        · simp [mask,ha]
      exact congrArg (fun X : Matrix2 => d (some i) k x • X) he
  let w : SU2 := ⟨V u,hu⟩
  have hV : Φ u (fun i => V u * Q i * (V u)ᴴ) = V u * Φ u Q * (V u)ᴴ :=
    ((hΦ u).2.2 H).1 w
  have hJ : Φ u (fun i => ((g : Matrix2) * V u) * Q i * ((g : Matrix2) * V u)ᴴ) =
      ((g : Matrix2) * V u) * Φ u Q * ((g : Matrix2) * V u)ᴴ :=
    ((hΦ u).2.2 H).1 (g * w)
  change (g : Matrix2) * bank A u x k * (g : Matrix2)ᴴ =
    d u k x • Φ u (fun i => ((g : Matrix2) * V u) * Q i * ((g : Matrix2) * V u)ᴴ)
  rw [hbank,hV,hJ,mul_smul_comm,smul_mul_assoc,Matrix.conjTranspose_mul]
  simp only [mul_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalEveryClockBankIsOneSmoothTupleInTheTrueSignedMovingFrame
