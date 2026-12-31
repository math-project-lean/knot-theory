import KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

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
open scoped unitInterval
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
open private actualDoubleChronologicalTransport actualDoubleChronologicalTransport_deriv
  actualDoubleChronologicalTransport_unitary
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedPrefixAndThePeriodAreTheSameParameterizedEndTransport

private theorem scaled_tangent {K : Representative}
    (γ : ℝ → Complement K) (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) (a t : ℝ) :
    realCurveTangent (𝓡 3) (fun u => γ (a*u)) t =
      a • realCurveTangent (𝓡 3) γ (a*t) := by
  let f : ℝ → ℝ := fun u => a*u
  have hf : HasFDerivAt f (a • ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).const_smul a
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (γ ∘ f) t
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  rw [mfderiv_comp t (hγ.mdifferentiableAt (by simp)) hf.hasMFDerivAt.mdifferentiableAt,
    hf.hasMFDerivAt.mfderiv]
  exact map_smul (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) γ (a*t)) a
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (a*t)).symm 1)

private theorem signed_equation (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (δ : ℝ) (hd : δ ∈ Icc (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ Icc (-δ) 1) :
    let V := fun s => physicalSeamTransport B hB hSu δ (a*s)
    V 0 = 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, V s ∈ SU2 ∧
      HasDerivWithinAt V (-((a • B (a*s)) * V s)) (Icc (0:ℝ) 1) s := by
  intro V
  have hm : MapsTo (fun s : ℝ => δ+a*s) (Icc (0:ℝ) 1) (Icc (0:ℝ) 2) := by
    intro s hs
    change δ+a*s ∈ Icc (0:ℝ) 2
    constructor
    · linarith [mul_le_mul_of_nonneg_right ha.1 hs.1, mul_le_mul_of_nonneg_left hs.2 hd.1]
    · linarith [mul_le_mul_of_nonneg_right ha.2 hs.1, hs.2, hd.2]
  constructor
  · change physicalSeamTransport B hB hSu δ (a*0) = 1
    rw [mul_zero, actual_shift_back_path B hB hSu δ hd (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp),
      nonflatMatrixTransport_initial]
  intro s hs
  refine ⟨actual_signed_transport_mem_SU2 B hB hSu δ ⟨hd.1, by linarith [hd.2]⟩ (a*s) (hm hs), ?_⟩
  let C : ℝ → Matrix2 := fun u => B (u-δ)
  have hC : Continuous C := hB.comp (continuous_id.sub continuous_const)
  have hSC : ∀ u, C u ∈ su2 := fun u => hSu (u-δ)
  let U := actualDoubleChronologicalTransport C hC hSC
  have hU := actualDoubleChronologicalTransport_deriv C hC hSC (hm hs)
  have ht : HasDerivWithinAt (fun x : ℝ => δ+a*x) a (Icc (0:ℝ) 1) s := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id s).const_mul a).const_add δ).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hV : HasDerivWithinAt (fun t : ℝ => U (δ+a*t))
      (a • (-(C (δ+a*s) * U (δ+a*s)))) (Icc (0:ℝ) 1) s :=
    by
      have hcomp := hU.scomp s ht hm
      exact hcomp
  have hR : HasDerivWithinAt (fun _ : ℝ => (U δ)ᴴ) 0 (Icc (0:ℝ) 1) s :=
    (hasDerivAt_const s ((U δ)ᴴ)).hasDerivWithinAt
  have h := matrix_hasDerivWithinAt_mul hV hR
  have he : C (δ+a*s) = B (a*s) := congrArg B (by ring : δ+a*s-δ = a*s)
  rw [he, smul_neg, neg_mul, mul_zero, add_zero] at h
  change HasDerivWithinAt (fun t : ℝ => U (δ+a*t) * (U δ)ᴴ)
    (-((a • B (a*s)) * (U (δ+a*s) * (U δ)ᴴ))) (Icc (0:ℝ) 1) s
  simpa only [Matrix.smul_mul, mul_assoc] using h

theorem the_actual_signed_prefix_and_the_whole_period_have_one_unitary_ordinary_differential_equation :
  ∀ {K : Representative} (G : IntrinsicGenerator K) (δ : ℝ), 0 < δ → δ ≤ 1/4 →
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (i : Fin G.arity) (z : ℂ) (a t : ℝ) => G.tori.q i (a * t, z)
    let launch := fun (i : Fin G.arity) (z : ℂ) (a : ℝ) (A : SmoothConnection K) (J : Matrix2) =>
      ∃ U : ℝ → Matrix2, U 0 = 1 ∧ U 1 = J ∧
        ∀ t ∈ I₀, U t ∈ SU2 ∧ HasDerivWithinAt U
          (-(A.val (path i z a t) (realCurveTangent (𝓡 3) (path i z a) t) * U t)) I₀ t
    (∀ (i : Fin G.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) (a : ℝ),
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (path i z a) ∧
      path i z a 0 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      path i z a 1 = G.tori.q i (a,z) ∧
      path i z 1 1 = G.tori.q ⟨0,G.arity_pos⟩ (0,z) ∧
      ∀ A : SmoothConnection K,
        launch i z 1 A (intrinsicHolonomyTuple G A z hz i : Matrix2) ∧
        (a ∈ Icc (-δ) 1 → launch i z a A (nativeSlotSeamTransport G A z hz δ i a))) ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (a : X → ℝ) (z : X → ℂ),
      ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ z O → (∀ x ∈ O, ‖z x‖ < 1) →
      ∀ i, ContMDiffOn 𝓘(ℝ,X × ℝ) (𝓡 3) ∞
        (fun h => path i (z h.1) (a h.1) h.2) (O ×ˢ Set.univ) := by
  intro K G δ hδ hδ' I₀ path launch
  have hd : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le, by linarith⟩
  constructor
  · intro i z hz a
    have hb := G.tori.common_base_arc i ⟨0,G.arity_pos⟩ 0 z
      (by simpa only [abs_zero] using G.tori.eta_pos) hz
    have hγ := G.tori.curve_smooth i z hz
    refine ⟨hγ.comp ((contDiff_const.mul contDiff_id).contMDiff :
      ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => a*t)), ?_, ?_, ?_, ?_⟩
    · simpa only [path, mul_zero] using hb
    · simp only [path, mul_one]
    · simpa only [path, mul_one, zero_add] using (G.tori.periodic i 0 z hz).trans hb
    intro A
    let B := physicalCoefficient G.tori A i z
    have hB : Continuous B := physicalCoefficient_continuous G.tori A i z hz
    have hSu : ∀ t, B t ∈ su2 := physicalCoefficient_mem_su2 G.tori A i z
    have allSigned (b : ℝ) (h : b ∈ Icc (-δ) 1) :
        launch i z b A (physicalSeamTransport B hB hSu δ b) := by
      obtain ⟨h0, hode⟩ := signed_equation B hB hSu δ hd b h
      refine ⟨fun t => physicalSeamTransport B hB hSu δ (b*t), h0, ?_, ?_⟩
      · exact congrArg (physicalSeamTransport B hB hSu δ) (mul_one b)
      intro t ht
      have he : A.val (path i z b t) (realCurveTangent (𝓡 3) (path i z b) t) =
          b • B (b*t) := by
        have htan : realCurveTangent (𝓡 3) (path i z b) t =
            b • realCurveTangent (𝓡 3) (G.tori.curve i z) (b*t) :=
          scaled_tangent _ hγ b t
        rw [htan, map_smul]
        rfl
      rw [he]
      exact hode t ht
    refine ⟨?_, allSigned a⟩
    have he : physicalSeamTransport B hB hSu δ 1 =
        (intrinsicHolonomyTuple G A z hz i : Matrix2) :=
      (actual_shift_back_path B hB hSu δ hd (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)).trans
        (actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i)
    rw [← he]
    exact allSigned 1 ⟨by linarith, le_rfl⟩
  · intro X _ _ O a z ha hz hnorm i
    let S : Set (X × ℝ) := O ×ˢ Set.univ
    let F : X × ℝ → ℝ × ℂ := fun h => (a h.1 * h.2, z h.1)
    have hm : MapsTo (@Prod.fst X ℝ) S O := fun _ hx => hx.1
    have hF : ContDiffOn ℝ ∞ F S :=
      ((ha.comp contDiff_fst.contDiffOn hm).mul contDiff_snd.contDiffOn).prodMk
        (hz.comp contDiff_fst.contDiffOn hm)
    have hq : ContMDiffOn 𝓘(ℝ,ℝ × ℂ) (𝓡 3) ∞ (G.tori.q i)
        {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
      fun p hp => (G.tori.smooth_at i p.1 p.2 hp).contMDiffWithinAt
    exact hq.comp hF.contMDiffOn (fun x hx => (hnorm x.1 hx.1).le)

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedPrefixAndThePeriodAreTheSameParameterizedEndTransport
