import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveCommonRegularParameters

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm (RealForm)
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open scoped SchwartzMap LineDeriv
open scoped FourierTransform
open KnotHolonomy.ProofContracts20261013.AnalyticRegularity
open KnotHolonomy.ProofExecution20261020
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open TopologicalSpace

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.Dots.Development.HolonomyPerturbation

open KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveCommonRegularParameters

namespace KnotHolonomy.ProofExecution20261113.TheActualFredholmParameterLiftsGiveOneRegularSequenceForAllOpenCharts

universe u v


private theorem orthogonalRangeLift {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Q : X →L[ℝ] Y) (hQ : Q.IsFredholm) :
    ∃ A : Q.range →L[ℝ] X, ∀ t : Q.range, A t ∈ Q.kerᗮ ∧ Q (A t) = t := by
  have : CompleteSpace Q.ker := Q.isClosed_ker.isComplete.completeSpace_coe
  have : CompleteSpace Q.range := hQ.isClosed_range.isComplete.completeSpace_coe
  let T : Q.kerᗮ →L[ℝ] Q.range :=
    (Q.domRestrict Q.kerᗮ).codRestrict Q.range (fun x => ⟨x, rfl⟩)
  have hi : Injective T := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : (x : X) - y ∈ Q.ker := by
      change Q ((x : X) - y) = 0
      rw [map_sub, show Q (x : X) = Q (y : X) from congrArg Subtype.val h, sub_self]
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((Q.ker.mem_orthogonal _).mp (Q.kerᗮ.sub_mem x.property y.property) _ hk)
  have hs : Surjective T := by
    rintro ⟨_, x, rfl⟩
    refine ⟨⟨x - Q.ker.starProjection x, Q.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    apply Subtype.ext
    change Q (x - Q.ker.starProjection x) = Q x
    rw [map_sub, show Q (Q.ker.starProjection x) = 0 from Q.ker.starProjection_apply_mem x,
      sub_zero]
  let e := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨Q.kerᗮ.subtypeL.comp e.symm.toContinuousLinearMap, fun t => ?_⟩
  exact ⟨(e.symm t).property, congrArg Subtype.val (e.apply_symm_apply t)⟩


/-- Use the actual cokernel projection as Euclidean coordinates and transport
the given parameter lift through the inverse coordinate map. -/
private theorem splitWithParameterLift {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Q : X →L[ℝ] Y) (B : Perturbation →L[ℝ] Y)
    (hQ : Q.IsFredholm) [FiniteDimensional ℝ Q.rangeᗮ]
    (T : Q.rangeᗮ →L[ℝ] Perturbation)
    (hT : ∀ z : Q.rangeᗮ, Q.rangeᗮ.orthogonalProjectionOnto (B (T z)) = z) :
    ∃ (c : ℕ) (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
      (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
      (L : EuclideanSpace ℝ (Fin c) →L[ℝ] Perturbation),
      ell.comp Q = 0 ∧ ell.comp S = ContinuousLinearMap.id ℝ _ ∧
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell ∧
      (∀ y, R y ∈ Q.kerᗮ) ∧
      (ell.comp B).comp ((ContinuousLinearMap.id ℝ Perturbation).comp L) =
        ContinuousLinearMap.id ℝ _ := by
  let : CompleteSpace Q.range := hQ.isClosed_range.isComplete.completeSpace_coe
  let Ck := Q.rangeᗮ
  let c := Module.finrank ℝ Ck
  let e := (stdOrthonormalBasis ℝ Ck).repr
  let ell := e.toContinuousLinearEquiv.toContinuousLinearMap.comp Ck.orthogonalProjectionOnto
  let S := Ck.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨A, hA⟩ := orthogonalRangeLift Q hQ
  let R := A.comp Q.range.orthogonalProjectionOnto
  refine ⟨c, ell, S, R, L, ?_, ?_, ?_, fun y => (hA _).1, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change e (Ck.orthogonalProjectionOnto (Q x)) = 0
    rw [Q.range.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (show Q x ∈ Q.range from ⟨x, rfl⟩), map_zero]
  · apply ContinuousLinearMap.ext
    intro z
    change e (Ck.orthogonalProjectionOnto (e.symm z : Y)) = z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro y
    change Q (A (Q.range.orthogonalProjectionOnto y)) =
      y - ((e.symm (e (Ck.orthogonalProjectionOnto y))) : Y)
    rw [(hA _).2, e.symm_apply_apply]
    change Q.range.starProjection y = y - Ck.starProjection y
    rw [Q.range.starProjection_orthogonal_val, sub_sub_cancel]
  · apply ContinuousLinearMap.ext
    intro z
    change e (Ck.orthogonalProjectionOnto (B (T (e.symm z)))) = z
    rw [hT, e.apply_symm_apply]

/-- Put the parameter first for the body Sard theorem. The swap changes the
order of the two columns without changing either derivative. -/
private theorem singleChartRegularSet {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X × Perturbation → Y) (O : Set (X × Perturbation))
    (OP : Set Perturbation) (hOP : IsOpen OP) (h0 : (0 : Perturbation) ∈ OP)
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (hPoint : ∀ (x : X) (p : Perturbation), (x,p) ∈ O → p ∈ OP → F (x,p) = 0 →
      let D := fderiv ℝ F (x,p)
      let Q := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
      let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
      let Ck := Q.rangeᗮ
      Q.IsFredholm ∧ FiniteDimensional ℝ Ck ∧
        ∃ T : Ck →L[ℝ] Perturbation, ∀ z : Ck, Ck.orthogonalProjectionOnto (B (T z)) = z) :
    let G := {p ∈ OP | ∀ x : X, (x,p) ∈ O → F (x,p) = 0 →
      Surjective (fderiv ℝ (fun y : X => F (y,p)) x)}
    IsGδ G ∧ OP ⊆ closure G := by
  intro G
  let : SecondCountableTopology Perturbation := by
    -- Finite rational sequences are countable and approximate every ℓ¹ sequence.
    let A (n : ℕ) (a : Fin n → ℝ) : Perturbation := ∑ i, lp.single 1 i.val (a i)
    let qSeq (q : Σ n : ℕ, Fin n → ℚ) : Perturbation :=
      A q.1 (fun i => (q.2 i : ℝ))
    have hA (n : ℕ) : Continuous (A n) := by
      apply continuous_finsetSum
      intro i _
      have hs (a : ℝ) : lp.single (E := fun _ : ℕ => ℝ) 1 i.val a =
          a • lp.single (E := fun _ : ℕ => ℝ) 1 i.val (1 : ℝ) := by
        simpa only [smul_eq_mul, mul_one] using
          lp.single_smul (E := fun _ : ℕ => ℝ) 1 i.val a (1 : ℝ)
      have hfun := funext (fun a : Fin n → ℝ => hs (a i))
      rw [hfun]
      exact (continuous_apply i).smul continuous_const
    have hdense : DenseRange qSeq := by
      intro p
      have hTruncate : Tendsto (fun n => A n (fun i => p i.val)) atTop (𝓝 p) := by
        have hSum (n : ℕ) : A n (fun i => p i.val) =
            ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 1 i (p i) :=
          Fin.sum_univ_eq_sum_range (fun i => lp.single 1 i (p i)) n
        simp_rw [hSum]
        exact (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top p).tendsto_sum_nat
      refine isClosed_closure.mem_of_tendsto hTruncate (Eventually.of_forall fun n => ?_)
      have hRat : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      refine map_mem_closure (hA n) (hRat (fun i => p i.val)) ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨⟨n, q⟩, rfl⟩
    let : SeparableSpace Perturbation := SeparableSpace.of_denseRange qSeq hdense
    exact UniformSpace.secondCountable_of_separable Perturbation
  let swap : (Perturbation × X) ≃L[ℝ] (X × Perturbation) :=
    ContinuousLinearEquiv.prodComm ℝ Perturbation X
  let O' : Set (Perturbation × X) := swap ⁻¹' O
  let F' : Perturbation × X → Y := fun z => F (swap z)
  have hO' : IsOpen O' := hO.preimage swap.continuous
  have hF' : ContDiffOn ℝ ∞ F' O' :=
    hF.comp swap.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz => hz)
  obtain ⟨H, hH, hg, hd, _⟩ :=
    the_original_finite_body_shifts_give_the_same_common_regular_parameters
      Perturbation X Y Perturbation (fun _ => F') (fun _ => O') OP hOP h0
      (fun _ => ⟨hO', hF'⟩)
      (by
        intro _ z hz hp hzero
        let D := fderiv ℝ F (z.2,z.1)
        let Q := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
        let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
        have hz' : (z.2, z.1) ∈ O := hz
        have hzero' : F (z.2, z.1) = 0 := hzero
        obtain ⟨hQ, hFinite, T, hT⟩ := hPoint z.2 z.1 hz' hp hzero'
        let : FiniteDimensional ℝ Q.rangeᗮ := hFinite
        obtain ⟨c, ell, S, R, L, hEllQ, hEllS, hQR, hR, hLift⟩ :=
          splitWithParameterLift Q B hQ T hT
        have hD : HasFDerivAt F D (z.2,z.1) :=
          ((hF.differentiableOn (by simp) _ hz').differentiableAt
            (hO.mem_nhds hz')).hasFDerivAt
        have hSwap :
            D.comp swap.toContinuousLinearMap =
              B.comp (ContinuousLinearMap.fst ℝ Perturbation X) +
              Q.comp (ContinuousLinearMap.snd ℝ Perturbation X) := by
          apply ContinuousLinearMap.ext
          intro w
          change D (w.2,w.1) = D (0,w.1) + D (w.2,0)
          rw [← map_add]
          simp
        have hDeriv : HasFDerivAt F' (D.comp swap.toContinuousLinearMap) z :=
          hD.comp z swap.toContinuousLinearMap.hasFDerivAt
        exact ⟨c, Q, B, ell, S, R, ContinuousLinearMap.id ℝ Perturbation, L,
          hQ, hEllQ, hEllS, hQR, hR, hLift, hSwap ▸ hDeriv⟩)
  have hEq : H = G := by
    rw [hH]
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, hp.2 0⟩
    · intro hp
      exact ⟨hp.1, fun _ => hp.2⟩
  rw [hEq] at hg hd
  exact ⟨hg, hd⟩

private theorem puncturedBaire {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] [Nontrivial D] (U : Set D) (hU : IsOpen U) (H : ℕ → Set D)
    (hg : ∀ n, IsGδ (H n)) (hd : ∀ n, U ⊆ closure (H n)) :
    U ⊆ closure ((⋂ n, H n) \ {0}) := by
  let V : ℕ → Set D := fun n => H n ∪ Uᶜ
  have hV (n : ℕ) : IsGδ (V n) := (hg n).union hU.isClosed_compl.isGδ
  have hdV (n : ℕ) : Dense (V n) := by
    intro x
    by_cases hx : x ∈ U
    · exact closure_mono Set.subset_union_left (hd n hx)
    · exact subset_closure (Or.inr hx)
  have hA : Dense ((⋂ n, V n) ∩ ({0} : Set D)ᶜ) :=
    Dense.inter_of_Gδ (IsGδ.iInter hV) isClosed_singleton.isOpen_compl.isGδ
      (dense_iInter_of_Gδ hV hdV) (dense_compl_singleton (0 : D))
  have hsub : U ∩ ((⋂ n, V n) ∩ ({0} : Set D)ᶜ) ⊆ ((⋂ n, H n) \ {0}) := by
    rintro x ⟨hx, hVx, hx0⟩
    refine ⟨Set.mem_iInter.mpr (fun n => ?_), hx0⟩
    exact (Set.mem_iInter.mp hVx n).resolve_right (fun h => h hx)
  intro x hx
  exact closure_mono hsub (hU.inter_closure ⟨hx, hA x⟩)

/-- At each step impose both the prescribed bound and the previous positive norm. -/
private theorem decreasingSelection {D : Type*} [NormedAddCommGroup D] (G : Set D)
    (hG : (0 : D) ∈ closure (G \ {0})) (budget : ℕ → ℝ) (hb : ∀ j, 0 < budget j) :
    ∃ p : ℕ → D, Tendsto p atTop (𝓝 0) ∧ Function.Injective p ∧
      (∀ j, p j ∈ G ∧ 0 < ‖p j‖ ∧ ‖p j‖ < min (budget j) (1 / (j + 1 : ℝ))) ∧
      StrictAnti (fun j => ‖p j‖) := by
  let δ (j : ℕ) := min (budget j) (1 / (j + 1 : ℝ))
  let A := {x : D // x ∈ G ∧ 0 < ‖x‖}
  have hex (j : ℕ) (r : ℝ) (hr : 0 < r) : ∃ q : A, ‖q.val‖ < δ j ∧ ‖q.val‖ < r := by
    have hδ : 0 < δ j := lt_min (hb j) (by positivity)
    obtain ⟨x, hx, hn⟩ := Metric.mem_closure_iff.mp hG _ (lt_min hδ hr)
    have hnorm : ‖x‖ < min (δ j) r := by simpa only [dist_zero_left] using hn
    exact ⟨⟨x, hx.1, norm_pos_iff.mpr hx.2⟩, lt_min_iff.mp hnorm⟩
  choose pick hpick using hex
  let q : ℕ → A := Nat.rec (pick 0 1 one_pos)
    (fun j x => pick (j + 1) ‖x.val‖ x.property.2)
  let p : ℕ → D := fun j => (q j).val
  have hbound : ∀ j, ‖p j‖ < δ j := by
    rintro (_|j)
    · exact (hpick 0 1 one_pos).1
    · exact (hpick (j + 1) ‖p j‖ (q j).property.2).1
  have hanti : StrictAnti (fun j => ‖p j‖) :=
    strictAnti_nat_of_succ_lt fun j => (hpick (j + 1) ‖p j‖ (q j).property.2).2
  refine ⟨p, ?_, fun _ _ h => hanti.injective (congrArg norm h),
    fun j => ⟨(q j).property.1, (q j).property.2, hbound j⟩, hanti⟩
  apply squeeze_zero_norm (fun j => (hbound j).le.trans (min_le_right _ _))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem the_actual_mixed_cokernel_lifts_on_countably_many_open_charts_give_a_punctured_common_regular_sequence :
  ∀ (Xs : ℕ → Type u) (Ys : ℕ → Type v)
      [∀ n, NormedAddCommGroup (Xs n)] [∀ n, InnerProductSpace ℝ (Xs n)]
      [∀ n, CompleteSpace (Xs n)] [∀ n, SecondCountableTopology (Xs n)]
      [∀ n, NormedAddCommGroup (Ys n)] [∀ n, InnerProductSpace ℝ (Ys n)]
      [∀ n, CompleteSpace (Ys n)],
    ∀ (Eqn : ∀ n, Xs n × Perturbation → Ys n)
      (O : ∀ n, Set (Xs n × Perturbation)) (OP : Set Perturbation),
    IsOpen OP → (0 : Perturbation) ∈ OP →
    (∀ n, IsOpen (O n) ∧ ContDiffOn ℝ ∞ (Eqn n) (O n)) →
    let Diff := fun n (x : Xs n) (p : Perturbation) => fderiv ℝ (Eqn n) (x,p)
    (∀ n (x₁ : Xs n) b, (x₁,b) ∈ O n → b ∈ OP → Eqn n (x₁,b) = 0 →
      let D₁ := Diff n x₁ b
      let A₁ := D₁.comp (ContinuousLinearMap.inl ℝ (Xs n) Perturbation)
      let B₁ := D₁.comp (ContinuousLinearMap.inr ℝ (Xs n) Perturbation)
      let Ck := A₁.rangeᗮ
      A₁.IsFredholm ∧
      FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
        ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z) →
    ∃ G : Set Perturbation,
      G = {p ∈ OP | ∀ (n : ℕ) (x : Xs n), (x,p) ∈ O n → Eqn n (x,p) = 0 →
        Function.Surjective (fderiv ℝ (fun y => Eqn n (y,p)) x)} ∧
      IsGδ G ∧ OP ⊆ closure (G \ {0}) ∧
      ∀ budget : ℕ → ℝ, (∀ j, 0 < budget j) →
        ∃ p : ℕ → Perturbation, Tendsto p atTop (𝓝 0) ∧ Function.Injective p ∧
          (∀ j, p j ∈ G ∧ 0 < ‖p j‖ ∧ ‖p j‖ < min (budget j) (1 / (j + 1 : ℝ))) ∧
          StrictAnti (fun j => ‖p j‖) := by
  intro Xs Ys _ _ _ _ _ _ _ Eqn O OP hOP h0 hCharts Diff hPoint
  let H : ℕ → Set Perturbation := fun n =>
    {p ∈ OP | ∀ x : Xs n, (x,p) ∈ O n → Eqn n (x,p) = 0 →
      Surjective (fderiv ℝ (fun y => Eqn n (y,p)) x)}
  have hChart (n : ℕ) : IsGδ (H n) ∧ OP ⊆ closure (H n) :=
    singleChartRegularSet (Eqn n) (O n) OP hOP h0 (hCharts n).1 (hCharts n).2 (hPoint n)
  have hGδ (n : ℕ) : IsGδ (H n) := (hChart n).1
  let : Nontrivial Perturbation := by
    refine ⟨⟨lp.single 1 (0 : ℕ) (1 : ℝ), 0, ?_⟩⟩
    intro h
    have hCoord := congrArg (fun p : Perturbation => p 0) h
    rw [lp.single_apply_self] at hCoord
    exact one_ne_zero hCoord
  have hDense := puncturedBaire OP hOP H hGδ (fun n => (hChart n).2)
  refine ⟨⋂ n, H n, ?_, IsGδ.iInter hGδ, hDense, decreasingSelection _ (hDense h0)⟩
  ext p
  constructor
  · intro hp
    exact ⟨(Set.mem_iInter.mp hp 0).1, fun n => (Set.mem_iInter.mp hp n).2⟩
  · intro hp
    exact Set.mem_iInter.mpr (fun n => ⟨hp.1, hp.2 n⟩)

end KnotHolonomy.ProofExecution20261113.TheActualFredholmParameterLiftsGiveOneRegularSequenceForAllOpenCharts
