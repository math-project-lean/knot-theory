import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.NativeMeridianArgumentOriginalBoundaryCollar

noncomputable section
open Set Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.RepresentationDeformation KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
attribute [local instance] nativeSU2Module
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1128:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7a8450373538_B1128_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open Function
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family

set_option backward.isDefEq.respectTransparency false in
private theorem meridian_pullbacks_agree (K : Representative) (omega : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hCollar : FixedCone.NativeCollarNormalForm K A omega β (innerRadius K))
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (hInner : r < innerRadius K)
    (s : Circle) (t : ℝ) :
    A (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) =
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) := by
  let src : ℝ → Source := radialSource r ∘ (planeToTorus ∘ meridianPlaneLift s)
  have hRadius (a : ℝ) : ‖(src a).2‖ = r :=
    (radialSource_norm r _).trans (abs_of_pos hr)
  let γ (a : ℝ) : nativeTubeSourceOpen K := ⟨src a, by
    constructor
    · change ‖(src a).2‖ < tubeRadius K
      rwa [hRadius a]
    · change (src a).2 ≠ 0
      intro hn
      exact hr.ne' (by rw [← hRadius a, hn, norm_zero])⟩
  have hSrc : ContMDiff 𝓘(ℝ, ℝ) sourceModel ∞ src :=
    (radialSource_contMDiff r).comp
      (planeToTorus_contMDiff.comp (meridianPlaneLift_contDiff s).contMDiff)
  have hGamma : ContMDiff 𝓘(ℝ, ℝ) sourceModel ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) γ).mp hSrc
  let u : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  let v : TangentSpace sourceModel (γ t) := realCurveTangent sourceModel γ t
  let inc : nativeTubeSourceOpen K → Source := fun z => (z : Source)
  have hInc : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  have hSrcDeriv := mfderiv_comp t
    ((hInc (γ t)).mdifferentiableAt (by simp)) ((hGamma t).mdifferentiableAt (by simp))
  have hTangent : nativeTubeSourceDerivativeEquiv K (γ t) v =
      mfderiv 𝓘(ℝ, ℝ) sourceModel src t u := by
    change (mfderiv sourceModel sourceModel inc (γ t))
      (mfderiv 𝓘(ℝ, ℝ) sourceModel γ t u) = _
    exact congrArg (fun L => L u) hSrcDeriv.symm
  have hConstant : (Prod.fst : Source → Circle) ∘ src = fun _ => s := by
    funext a
    exact (congrArg Prod.fst (planeToTorus_meridianPlaneLift s a))
  have hFst : MDifferentiableAt sourceModel (𝓡 1) (Prod.fst : Source → Circle) (src t) :=
    mdifferentiableAt_fst
  have hFstDeriv := mfderiv_comp t hFst ((hSrc t).mdifferentiableAt (by simp))
  rw [hConstant, mfderiv_const, mfderiv_fst] at hFstDeriv
  have hLong : (nativeTubeSourceDerivativeEquiv K (γ t) v).1 = 0 := by
    rw [hTangent]
    have hc := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) s =>
      L u) hFstDeriv.symm
    change (mfderiv 𝓘(ℝ, ℝ) sourceModel src t u).1 = 0 at hc
    exact hc
  have hNorm : ‖(γ t).1.2‖ < innerRadius K := (hRadius t).trans_lt hInner
  have hA := hCollar (γ t) hNorm v
  have hRef := FixedConeBridge.native_reference_normalForm K omega (γ t) hNorm v
  have hPullback : nativeTubeMatrixPullback K A (γ t) v =
      nativeTubeMatrixPullback K (referenceConnection K omega) (γ t) v := by
    rw [hA, hRef, hLong]
    simp
  have hCurve : meridianCurve K r hr hrR s = nativeTubeParam K ∘ γ := by
    funext a
    apply Subtype.ext
    rfl
  rw [hCurve]
  change A ((nativeTubeParam K ∘ γ) t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (nativeTubeParam K ∘ γ) t u) =
    referenceConnection K omega ((nativeTubeParam K ∘ γ) t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (nativeTubeParam K ∘ γ) t u)
  rw [mfderiv_comp t (((nativeTubeParam_contMDiff K) (γ t)).mdifferentiableAt (by simp))
    ((hGamma t).mdifferentiableAt (by simp))]
  exact hPullback

private theorem positive_deck_is_meridian (omega : ℝ) :
    deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) =
      SU2Characters.meridian (2 * Real.pi * omega) := by
  apply Subtype.ext
  change planeTransportMatrix omega 0 (deckEmbedding (1, 0)) =
    (SU2Characters.meridian (2 * Real.pi * omega) : Matrix2)
  rw [SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  have hPhase : transportPhase 1 (phaseFunctional omega 0 (deckEmbedding (1, 0))) =
      (↑(2 * Real.pi * omega) : ℂ) * Complex.I := by
    simp [transportPhase, deckEmbedding]
    ring
  simp only [planeTransportMatrix, boundaryTransportMatrix, hPhase, Complex.ofReal_neg, neg_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_lie_mem_invariants (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (hDiag : ∀ p v, ∃ c : ℝ, A p v = c • H) (b : Complement K) :
    diagonalLie ∈ (adjointRep (complementFlatHolonomy K A hA hreg hflat b)).ρ.invariants := by
  have hComm (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      A p v * H = H * A p v := by
    obtain ⟨c,hc⟩ := hDiag p v
    rw [hc, Matrix.smul_mul, Matrix.mul_smul]
  intro g
  change adjointLinear (complementFlatHolonomy K A hA hreg hflat b g) diagonalLie = diagonalLie
  apply (adjoint_fixed_iff_matrix_commute _ diagonalLie).mpr
  exact parallelFrameTransport_commutes_H
    (complementParallelCover K A hA hreg hflat) A
    (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) hComm g

run_cmd recordBoundary "LITERAL_MERIDIAN_PULLBACK_PHASE_AND_DIAGONAL_TRANSPORT"


set_option linter.unusedVariables false in
theorem the_same_diagonal_boundary_has_actual_meridional_cartan_invariants :
∀ (K : Representative) (omega : ℝ), 0 < omega → omega < 1 / 2 →
  ∀ (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (hflat : ∀ p, complementCurvature K A.val p = 0)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ),
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeCollarNormalForm K A.val omega beta (innerRadius K) →
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      ∃ c : ℝ, A.val p v = c • KnotHolonomy.Analysis.SU2AngularConnection.H) →
    ∀ (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r < innerRadius K)
      (s : Circle),
    let meridian := meridianCurve K r hr hrR s;
    let rho := complementFlatHolonomy K A.val A.property.1 A.property.2 hflat (meridian 0);
    let mu := FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop K r hr hrR s⟧;
    (∀ t : ℝ, A.val (meridian t) (realCurveTangent (𝓡 3) meridian t) =
      referenceConnection K omega (meridian t) (realCurveTangent (𝓡 3) meridian t)) ∧
    rho mu = deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) ∧
    (adjointRep rho).ρ.invariants = Submodule.span ℝ {diagonalLie}

:= by
  classical
  intro K omega homega hUpper A hflat β hCollar hDiag r hr hrR hinner s meridian ρ μ
  have hMatch := meridian_pullbacks_agree K omega A.val β hCollar r hr hrR hinner s
  have hHol : ρ μ = deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) :=
    complementFlatHolonomy_positiveMeridian K A.val A.property.1 A.property.2 hflat
      omega r hr hrR hinner.le s hMatch
  refine ⟨hMatch,hHol,le_antisymm ?_ ?_⟩
  · have hθpos : 0 < 2 * Real.pi * omega := mul_pos (by positivity) homega
    have hθlt : 2 * Real.pi * omega < Real.pi := by
      calc
        _ < (2 * Real.pi) * (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hUpper (by positivity)
        _ = _ := by ring
    have hSin : Real.sin (2 * Real.pi * omega) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt).ne'
    intro Y hY
    have hfix : adjointLinear (ρ μ) Y = Y := hY μ
    rw [hHol, positive_deck_is_meridian] at hfix
    obtain ⟨c,hc⟩ := (adjoint_meridian_fixed_iff _ hSin Y).mp hfix
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton diagonalLie))
  · apply Submodule.span_le.mpr
    intro Y hY
    rw [Set.mem_singleton_iff] at hY
    subst Y
    exact diagonal_lie_mem_invariants K A.val A.property.1 A.property.2 hflat hDiag (meridian 0)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
