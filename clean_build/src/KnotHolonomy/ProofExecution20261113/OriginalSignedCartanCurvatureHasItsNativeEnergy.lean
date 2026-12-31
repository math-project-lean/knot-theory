import KnotHolonomy.ProofExecution20261113.OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open Set Filter Function Manifold Bundle Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy
open OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private restrictedFrame from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 48000000
set_option maxRecDepth 18000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy

universe u

private abbrev opMatrix : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) :=
  Matrix.toEuclideanCLM

private def unitaryMatrixFrame (U : SU2) : SU2Model ≃ₗᵢ[ℂ] SU2Model := by
  have hU : (U : Matrix2) ∈ unitary Matrix2 := U.property.1
  refine Unitary.linearIsometryEquiv ⟨opMatrix (U : Matrix2), ?_⟩
  refine ⟨?_, ?_⟩
  · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hU, map_one]
  · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hU, map_one]

private def matrixReadout : ASDAdjoint.AdjointModel →L[ℝ] Matrix2 :=
  ((opMatrix.symm.toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
    (ASDAdjoint.AdjointFiber.endInclusion SU2Model).toLinearMap).toContinuousLinearMap

private def readoutNorm : ℝ := ‖matrixReadout‖

private theorem readoutNorm_nonneg : 0 ≤ readoutNorm :=
  norm_nonneg matrixReadout

private theorem matrix_read_comparison
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.Fiber E q) (M : Matrix2)
    (hM : ∀ s, opMatrix M (U s) = U (ASDAdjoint.AdjointFiber.toEnd _ T s)) :
    ‖M‖ ≤ ‖matrixReadout‖ * ‖T‖ := by
  let R := AdjointUnitaryConjugation.adjointConjugation E q U
  have hr := congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q U) T
  have hM' : opMatrix M = ASDAdjoint.AdjointFiber.toEnd SU2Model (R T) := by
    change opMatrix M = ASDAdjoint.AdjointFiber.toEnd SU2Model
      (AdjointUnitaryConjugation.adjointConjugation E q U T)
    rw [hr]
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,rfl⟩ := U.surjective w
    change opMatrix M (U s) =
      U (ASDAdjoint.AdjointFiber.toEnd _ T (U.symm (U s)))
    rw [U.symm_apply_apply]
    exact hM s
  have hMatrix : M = matrixReadout (R T) := by
    calc
      M = opMatrix.symm (opMatrix M) := (opMatrix.symm_apply_apply M).symm
      _ = opMatrix.symm (ASDAdjoint.AdjointFiber.toEnd SU2Model (R T)) := congrArg (fun Z => opMatrix.symm Z) hM'
      _ = matrixReadout (R T) := rfl
  calc
    ‖M‖ = ‖matrixReadout (R T)‖ := congrArg norm hMatrix
    _ ≤ ‖matrixReadout‖ * ‖R T‖ := matrixReadout.le_opNorm (R T)
    _ = _ := by rw [R.norm_map]

private theorem ae_inside_unit_disk :
    ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)), ‖z‖ < 1 := by
  have hSphere : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 :=
    (volume : Measure ℂ).addHaar_sphere_of_ne_zero 0 one_ne_zero
  have he : ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)),
      z ∉ Metric.sphere (0 : ℂ) 1 :=
    ae_iff.mpr (by
      simp only [not_not]
      change ((volume : Measure ℂ).restrict (Metric.closedBall 0 1)) (Metric.sphere 0 1) = 0
      rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
      exact measure_mono_null Set.inter_subset_left hSphere)
  filter_upwards [he, ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hn hc
  exact lt_of_le_of_ne (by simpa only [Metric.mem_closedBall, dist_zero_right] using hc)
    (by simpa only [Metric.mem_sphere, dist_zero_right] using hn)

/-- The Cartan curvature is the actual fixed-end-frame matrix of the native
two-form. A single fixed-model operator norm suffices for the entire slab. -/
theorem the_same_signed_cartan_insertion_has_its_native_slab_energy :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ (e : Bool) (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e))
        (i : Fin G.arity) (l h : ℝ), 1 < l →
      let Y₀ := ℝ × ℂ
      let X := ℝ × Y₀
      let I := 𝓘(ℝ, X)
      let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
      let O : Set X := Set.univ ×ˢ V
      let Q : X → P := fun x => (c e (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
      let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) '' {x | x.2.val ∈ Icc l h}
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
          (_R : EndRestrictionOutput S A.val.val) (F : ASDClosedGraph.TwoForm S.bundle),
          ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F →
          ((SmoothTensor ASDAdjoint.AdjointModel (fun q => (F q).toContinuousMultilinearMap)) ∨
            ∃ (b : ActualCore S) (A₀ : ASDConfiguration.SmoothSU2Connection S.bundle),
              sameNativeSmoothPrototype S b A₀ F) →
        ∃ B : X → X →L[ℝ] Matrix2,
          ContDiffOn ℝ ∞ B O ∧
          (∀ x ∈ O, ∀ v w, ∀ M : Matrix2,
            (∀ s : S.bundle.Fiber (Q x),
              (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model)) M (ASDReference.endCoefficient S.bundle e (Q x) s) =
                ASDReference.endCoefficient S.bundle e (Q x)
                  (ASDAdjoint.AdjointFiber.toEnd _
                    (F (Q x) ![mfderiv I (𝓡 4) Q x v,mfderiv I (𝓡 4) Q x w]) s)) →
            M = matrixFormCurvature B x v w) ∧
          ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ (a : Y₀ → ℝ),
            ContDiffOn ℝ ∞ a V →
            (∀ y ∈ V, a y ∈ Icc (-δ) 1) →
            ∀ (v : Y₀ → Y₀), (∀ y, ‖v y‖ ≤ 1) →
            let H : X → X := fun p => (a p.2 * p.1,p.2)
            let k : ℝ → Y₀ → Matrix2 := fun s y => matrixFormCurvature B (H (s,y))
              (fderiv ℝ H (s,y) (1,0)) (fderiv ℝ H (s,y) (0,v y))
            (∫⁻ t in Icc l h, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
              (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ‖k s (t,z)‖) ^ (2 : ℕ)) ≤
              ENNReal.ofReal C *
                ∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure := by
  classical
  intro K d ν omega S hS hν P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  obtain ⟨c,hc,hParent⟩ := the_same_native_signed_tube_insertion_has_its_original_L2_energy S hS hν
  refine ⟨c,hc,?_⟩
  intro e G i l h hl Y₀ X I V O Q W
  obtain ⟨C,hC,hEnergy⟩ := hParent e G i l h hl
  let L : ℝ := readoutNorm
  let Lpos := ENNReal.ofReal L
  have hL : 0 ≤ L := readoutNorm_nonneg
  refine ⟨L ^ 2 * C, mul_nonneg (sq_nonneg L) hC, ?_⟩
  intro A R F hRep hSmooth
  obtain ⟨D,B,_,hB,_,hD,_,_,hCartan⟩ :=
    the_same_actual_unclocked_end_tube_reads_its_geometric_cartan_curvature
      S hS hν e (c e) (hc e) G i A R F hRep
  have inParent (x : X) (hx : x ∈ O) : 1 < x.2.1 ∧ ‖x.2.2‖ < 1 := hx.2
  let U (x : X) (hx : x ∈ O) : S.bundle.Fiber (Q x) ≃ₗᵢ[ℂ] SU2Model :=
    (restrictedFrame S.bundle (Q x) (Q x)).trans
      (unitaryMatrixFrame ⟨D (Q x) (Q x), (hD x (inParent x hx) (Q x)).1⟩)
  have hU (x : X) (hx : x ∈ O) (s : S.bundle.Fiber (Q x)) :
      U x hx s = ASDReference.endCoefficient S.bundle e (Q x) s :=
    (hD x (inParent x hx) (Q x)).2 s
  refine ⟨B,hB.mono (fun x hx => inParent x hx),?_,?_⟩
  · intro x hx v w M hM
    apply opMatrix.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨s,rfl⟩ := (U x hx).surjective z
    rw [hU x hx s]
    exact (hM s).trans (hCartan x (inParent x hx) v w s).symm
  intro δ hδ hδ₁ a ha haRange v hv H k
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  let a₀ : Y₀ → ℝ := V.piecewise a (fun _ => 0)
  have ha₀ : Measurable a₀ :=
    ha.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
  have ha₀Range (y : Y₀) (_ : ‖y.2‖ ≤ 1) : a₀ y ∈ Icc (-δ) 1 := by
    by_cases hy : y ∈ V
    · simpa [a₀, hy] using haRange y hy
    · simpa [a₀, hy] using (show (0 : ℝ) ∈ Icc (-δ) 1 from ⟨by linarith,zero_le_one⟩)
  let H₀ : X → X := fun p => (a₀ p.2 * p.1,p.2)
  let k₀ : ℝ → Y₀ → ℝ≥0∞ := fun s y =>
    let x := (a₀ y*s,y)
    let T := mfderiv I (𝓡 4) Q x
    ENNReal.ofReal ‖F (Q x) ![T (a₀ y,0), T (0,v y)]‖
  obtain ⟨hk₀,hkEnergy⟩ := hEnergy F hSmooth δ hδ hδ₁ a₀ ha₀ ha₀Range v hv
  have hPoint (s : ℝ) (y : Y₀) (hy : y ∈ V) :
      ENNReal.ofReal ‖k s y‖ ≤ Lpos * k₀ s y := by
    have hNear : ∀ᶠ z in 𝓝 y, z ∈ V := hV.mem_nhds hy
    have he : a₀ =ᶠ[𝓝 y] a :=
      hNear.mono fun _ hz => Set.piecewise_eq_of_mem _ _ _ hz
    have had : DifferentiableAt ℝ a y :=
      (ha y hy).contDiffAt (hV.mem_nhds hy) |>.differentiableAt (by simp)
    have had₀ : DifferentiableAt ℝ a₀ y := had.congr_of_eventuallyEq he
    have hH : H₀ =ᶠ[𝓝 (s,y)] H := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hV.mem_nhds hy)] with p hp
      change (a₀ p.2 * p.1,p.2) = (a p.2 * p.1,p.2)
      rw [show a₀ p.2 = a p.2 from Set.piecewise_eq_of_mem _ _ _ hp]
    have hComp : DifferentiableAt ℝ (fun p : X => a₀ p.2) (s,y) := by
      change DifferentiableAt ℝ (a₀ ∘ (Prod.snd : X → Y₀)) (s,y)
      exact had₀.comp (s,y) differentiableAt_snd
    have hFirst : DifferentiableAt ℝ (fun p : X => a₀ p.2 * p.1) (s,y) :=
      hComp.mul differentiableAt_fst
    have hdiff : DifferentiableAt ℝ H₀ (s,y) :=
      hFirst.prodMk differentiableAt_snd
    have hx : H (s,y) ∈ O := ⟨Set.mem_univ _,hy⟩
    have hHX : H₀ (s,y) = H (s,y) := hH.eq_of_nhds
    have hQ := (the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound
      S hS hν e (c e) (hc e) G i).1 (H (s,y)) hy.1 hy.2.le
    have hChain (w : X) :
        mfderiv I (𝓡 4) (Q ∘ H₀) (s,y) w =
          mfderiv I (𝓡 4) Q (H (s,y)) (fderiv ℝ H (s,y) w) := by
      have hQ₀ : MDifferentiableAt I (𝓡 4) Q (H₀ (s,y)) := by
        rw [hHX]
        exact hQ.mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp_apply (I := I) (I' := I) (I'' := 𝓡 4)
        (s,y) hQ₀ hdiff.mdifferentiableAt (show TangentSpace I (s,y) from w)
      rw [mfderiv_eq_fderiv, hH.fderiv_eq, hHX] at hcomp
      exact hcomp
    let T := mfderiv I (𝓡 4) Q (H (s,y))
    let T₀ := F (Q (H (s,y))) ![T (fderiv ℝ H (s,y) (1,0)),T (fderiv ℝ H (s,y) (0,v y))]
    have hRead : ∀ w, opMatrix (k s y) (U (H (s,y)) hx w) =
        U (H (s,y)) hx (ASDAdjoint.AdjointFiber.toEnd _ T₀ w) := by
      intro w
      rw [hU (H (s,y)) hx w,
        hU (H (s,y)) hx (ASDAdjoint.AdjointFiber.toEnd _ T₀ w)]
      exact hCartan (H (s,y)) (inParent (H (s,y)) hx)
        (fderiv ℝ H (s,y) (1,0)) (fderiv ℝ H (s,y) (0,v y)) w
    have hk : k₀ s y = ENNReal.ofReal ‖T₀‖ := by
      have hk' := hk₀ s y hy.1 hy.2.le had₀
      change k₀ s y = ENNReal.ofReal ‖F ((Q ∘ H₀) (s,y))
        ![mfderiv I (𝓡 4) (Q ∘ H₀) (s,y) (1,0), mfderiv I (𝓡 4) (Q ∘ H₀) (s,y) (0,v y)]‖ at hk'
      rw [hChain (1,0), hChain (0,v y)] at hk'
      -- Transport the base point in a scalar read whose slot variables already
      -- live in the fixed tangent model; no dependent norm rewriting is needed.
      let d₁ : Model 4 := T (fderiv ℝ H (s,y) (1,0))
      let d₂ : Model 4 := T (fderiv ℝ H (s,y) (0,v y))
      let readNorm (x : X) (v₁ v₂ : Model 4) : ℝ≥0∞ :=
        ENNReal.ofReal ‖F (Q x) ![v₁,v₂]‖
      change k₀ s y = readNorm (H₀ (s,y)) d₁ d₂ at hk'
      exact hk'.trans (congrArg (fun x => readNorm x d₁ d₂) hHX)
    rw [hk, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (matrix_read_comparison S.bundle (Q (H (s,y)))
      (U (H (s,y)) hx) T₀ _ hRead)
  have hOuter :
      (∫⁻ t in Icc l h, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ‖k s (t,z)‖) ^ (2 : ℕ)) ≤
        Lpos ^ (2 : ℕ) * (∫⁻ t in Icc l h, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
          (∫⁻ s in Icc (0 : ℝ) 1, k₀ s (t,z)) ^ (2 : ℕ)) := by
    have hFin : Lpos ^ (2 : ℕ) ≠ ⊤ := by simp [Lpos]
    rw [← lintegral_const_mul' _ _ hFin]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← lintegral_const_mul' _ _ hFin]
    apply lintegral_mono_ae
    filter_upwards [ae_inside_unit_disk] with z hz
    rw [← mul_pow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact pow_le_pow_left' (lintegral_mono fun s => hPoint s (t,z) ⟨hl.trans_le ht.1,hz⟩) 2
  refine hOuter.trans ((mul_le_mul_of_nonneg_left hkEnergy (by positivity)).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [show Lpos = ENNReal.ofReal L from rfl,
    ← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul (sq_nonneg _)]

end KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy
