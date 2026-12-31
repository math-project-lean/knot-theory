import KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHasItsActualCountableCenteredScalarKernelCover
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants

noncomputable section
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SphereIntegration MeasureTheory
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRoundIncomingScalarKernelIsExactlyItsPhysicalCartanLine

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1129:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f6fe8748151f_B1129_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofExecution20261021
open Task0608OriginalScalarProjection Task0608OriginalKernelNativeInput

attribute [local instance] nativeSU2Module boundaryMatrixAddCommGroup
  boundaryMatrixModule boundaryMatrixTopology LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem reference_stabilizer_reads_its_constant_zero_form
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    (fun p => referenceStabilizerH K hnu z₀ p) =ᵐ[patchedConeMeasure K nu]
      (fun _ => FixedCone.zeroFormInclusion referenceColor) := by
  let F := nativeZeroForm K (fun _ => referenceColor)
  let hF : NativeMemL2 K nu z₀ F :=
    nativeZeroForm_memL2 K hnu z₀ continuous_const 1 (fun _ => referenceColor_norm.le)
  change (fun p => toH K nu z₀ F hF p) =ᵐ[patchedConeMeasure K nu]
    (fun _ => FixedCone.zeroFormInclusion referenceColor)
  exact (toH_ae K nu z₀ F hF).trans
    (Filter.Eventually.of_forall (congrFun (nativeZeroForm_coordinates K nu z₀ _)))

private theorem scalar_projection_fixes_a_zero_form_read
    (K : Representative) (nu : ℝ) (u : FixedCone.H K nu)
    (f : Complement K → SU2HilbertTrace.HilbertSU2)
    (hf : (fun p => u p) =ᵐ[patchedConeMeasure K nu]
      fun p => FixedCone.zeroFormInclusion (f p)) :
    scalarProjectionH K nu u = u := by
  have hp (v : SU2HilbertTrace.HilbertSU2) :
      scalarCoefficientProjection (FixedCone.zeroFormInclusion v) =
        FixedCone.zeroFormInclusion v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [scalarCoefficientProjection_apply, FixedCone.zeroFormInclusion]
  apply Lp.ext
  filter_upwards [scalarProjectionH_ae K nu u,hf] with p hProj hRead
  calc
    _ = scalarCoefficientProjection (u p) := hProj
    _ = scalarCoefficientProjection (FixedCone.zeroFormInclusion (f p)) :=
      congrArg scalarCoefficientProjection hRead
    _ = FixedCone.zeroFormInclusion (f p) := hp (f p)
    _ = _ := hRead.symm

private theorem physical_scalar_kernel_is_the_reference_span
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (hflat : ∀ p, complementCurvature K A.val p = 0) (base : Complement K)
    (hInv : (adjointRep (complementFlatHolonomy K A.val A.property.1 A.property.2
      hflat base)).ρ.invariants = Submodule.span ℝ {diagonalLie}) :
    let T := minimalHessian K hnu z₀ A.val A.property.1 A.property.2;
    let cartan := referenceStabilizerH K hnu z₀;
    cartan ≠ 0 →
    (∃ h : cartan ∈ T.domain, T ⟨cartan,h⟩ = 0) →
    T.ker ⊓ LinearMap.ker ((scalarProjectionH K nu).toLinearMap - LinearMap.id) =
      Submodule.span ℝ {cartan} := by
  intro T cartan hNe hZero
  obtain ⟨Rgeom,S,D,hGeometry⟩ :=
    OriginalASDBoundaryHasItsActualCountableCenteredScalarKernelCover.the_original_boundary_has_the_literal_countable_centered_kernel_cover
      K z₀
  have hRegular : kphiNativeCanonicalRegularity K A.val := A.property.2
  obtain ⟨J,_⟩ :=
    Task0608KernelClassConstruction.actual_scalar_H0_equivalence_basepoint
      K hnu z₀ A.val A.property.1 hRegular hflat base Rgeom S D (fun _ => 1) hGeometry
  let rho := complementFlatHolonomy K A.val A.property.1 A.property.2 hflat base
  let sector : Submodule ℝ (FixedCone.H K nu) :=
    T.ker ⊓ LinearMap.ker ((scalarProjectionH K nu).toLinearMap - LinearMap.id)
  have hDiagonalNe : diagonalLie ≠ 0 := by
    intro hz
    have he := congrArg (fun V : su2 => (V : Matrix2) 0 0) hz
    simp [diagonalLie, KnotHolonomy.Analysis.SU2AngularConnection.H] at he
  have hDim : Module.finrank ℝ sector = 1 := by
    calc
      _ = Module.finrank ℝ (groupCohomology.H0 (adjointRep rho)) := J.finrank_eq
      _ = Module.finrank ℝ (adjointRep rho).ρ.invariants :=
        (groupCohomology.H0Iso (adjointRep rho)).toLinearEquiv.finrank_eq
      _ = 1 := by
        change Module.finrank ℝ (adjointRep (complementFlatHolonomy K A.val A.property.1
          A.property.2 hflat base)).ρ.invariants = 1
        rw [hInv]
        exact finrank_span_singleton hDiagonalNe
  have hCartanKer : cartan ∈ T.ker := by
    obtain ⟨hc,hVal⟩ := hZero
    exact LinearPMap.mem_ker_iff.mpr ⟨⟨cartan,hc⟩,rfl,hVal⟩
  have hScalar : scalarProjectionH K nu cartan = cartan :=
    scalar_projection_fixes_a_zero_form_read K nu cartan (fun _ => referenceColor)
      (reference_stabilizer_reads_its_constant_zero_form K hnu z₀)
  have hCartanScalar : cartan ∈ LinearMap.ker
      ((scalarProjectionH K nu).toLinearMap - LinearMap.id) := by
    apply LinearMap.mem_ker.mpr
    change scalarProjectionH K nu cartan - cartan = 0
    exact sub_eq_zero.mpr hScalar
  exact eq_span_singleton_of_mem_of_finrank_eq_one hDim
    (show cartan ∈ sector from ⟨hCartanKer,hCartanScalar⟩) hNe

run_cmd recordBoundary "SAME_H0_AND_ACTUAL_REFERENCE_STABILIZER_SPAN"

private theorem actual_cartan_scalar_read
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (T : FixedCone.H K nu →ₗ.[ℝ] FixedCone.H K nu)
    (hNe : referenceStabilizerH K hnu z₀ ≠ 0)
    (hSpan : T.ker ⊓ LinearMap.ker ((scalarProjectionH K nu).toLinearMap - LinearMap.id) =
      Submodule.span ℝ {referenceStabilizerH K hnu z₀}) :
    let mu := patchedConeMeasure K nu;
    let EndR := Lp SU2HilbertTrace.HilbertSU2 2 mu;
    ∃ fCartan : EndR,
      (fun p : Complement K => fCartan p) =ᵐ[mu] (fun _ => referenceColor) ∧
      fCartan ≠ 0 ∧
      ∀ (iota : EndR →ₗᵢ[ℝ] FixedCone.H K nu),
        (∀ f : EndR, (fun p : Complement K => iota f p) =ᵐ[mu]
          fun p => FixedCone.zeroFormInclusion (f p)) →
        iota fCartan = referenceStabilizerH K hnu z₀ ∧
        ∀ f : EndR, (iota f,0) ∈ T.graph ↔ ∃ a : ℝ, f = a • fCartan := by
  intro mu EndR
  let cartan := referenceStabilizerH K hnu z₀
  let : IsFiniteMeasure mu := patchedConeMeasure_isFinite K hnu
  have hConst : MemLp (fun _ : Complement K => referenceColor) 2 mu := memLp_const _
  let fCartan : EndR := hConst.toLp _
  have hRead : (fun p => fCartan p) =ᵐ[mu] (fun _ => referenceColor) := hConst.coeFn_toLp
  have hCartanRead : (fun p => cartan p) =ᵐ[mu] fun _ => FixedCone.zeroFormInclusion referenceColor :=
    reference_stabilizer_reads_its_constant_zero_form K hnu z₀
  have hfNe : fCartan ≠ 0 := by
    intro hz
    apply hNe
    apply Lp.ext
    filter_upwards [hRead,hCartanRead,Lp.coeFn_zero SU2HilbertTrace.HilbertSU2 2 mu,
      Lp.coeFn_zero SU2OneForm.RealForm 2 mu] with p hf hc hz₁ hz₂
    rw [hz] at hf
    calc
      cartan p = FixedCone.zeroFormInclusion referenceColor := hc
      _ = FixedCone.zeroFormInclusion ((0 : EndR) p) :=
        congrArg FixedCone.zeroFormInclusion hf.symm
      _ = 0 := (congrArg FixedCone.zeroFormInclusion hz₁).trans (map_zero _)
      _ = (0 : FixedCone.H K nu) p := hz₂.symm
  refine ⟨fCartan,hRead,hfNe,?_⟩
  intro iota hIota
  have hi : iota fCartan = cartan := by
    apply Lp.ext
    filter_upwards [hIota fCartan,hRead,hCartanRead] with p hi hf hc
    exact hi.trans ((congrArg FixedCone.zeroFormInclusion hf).trans hc.symm)
  refine ⟨hi,?_⟩
  intro f
  have hGraphKer (u : FixedCone.H K nu) : (u,0) ∈ T.graph ↔ u ∈ T.ker := by
    rw [LinearPMap.mem_graph_iff,LinearPMap.mem_ker_iff]
    exact exists_congr (fun _ => and_congr_left (fun _ => eq_comm))
  rw [hGraphKer]
  have hfScalar : iota f ∈ LinearMap.ker ((scalarProjectionH K nu).toLinearMap - LinearMap.id) := by
    apply LinearMap.mem_ker.mpr
    change scalarProjectionH K nu (iota f) - iota f = 0
    exact sub_eq_zero.mpr (scalar_projection_fixes_a_zero_form_read K nu (iota f) f (hIota f))
  constructor
  · intro hKer
    have ha : iota f ∈ T.ker ⊓ LinearMap.ker
        ((scalarProjectionH K nu).toLinearMap - LinearMap.id) := ⟨hKer,hfScalar⟩
    rw [hSpan] at ha
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ha
    refine ⟨a,iota.injective ?_⟩
    rw [map_smul, hi]
    exact ha.symm
  · rintro ⟨a,rfl⟩
    rw [map_smul, hi]
    have ha : a • cartan ∈ Submodule.span ℝ {cartan} :=
      Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
    have hk : a • cartan ∈ T.ker ⊓ LinearMap.ker
        ((scalarProjectionH K nu).toLinearMap - LinearMap.id) :=
      hSpan.symm ▸ ha
    exact hk.1

run_cmd recordBoundary "SAME_PHYSICAL_CONSTANT_AND_ALL_ZERO_FORM_INCLUSIONS"


set_option linter.unusedTactic false in
theorem the_original_round_incoming_scalar_kernel_is_its_exact_cartan_line :
  ∀ (Kout : Representative),
  ∀ (ν : ℕ) (hν : 0 < (ν : ℝ)) (ell : ℕ) (z₀ : Circle) (a b omega : ℝ),
    0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
    max (1 / (b-a)) (1 / boundaryGap a b) < (ν : ℝ) →
    (ν : ℝ) * omega = (ell : ℝ) →
  let K := ASDGeometry.endKnot (K := Kout) false;
  let zeta := fun p : Complement K => (p.val.val 2 : ℂ) + (p.val.val 3 : ℂ) * Complex.I;
    ∃ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K,
    (∀ p : Complement K, zeta p ≠ 0) ∧
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      A.val p v = (-omega * ((zeta p)⁻¹ * mvfderiv (𝓡 3) zeta p v).im) •
        KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
    (∀ p : Complement K, complementCurvature K A.val p = 0) ∧
    KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm K ν ell A ∧
    (∀ Aout : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
      (ASDGeometry.endKnot (K := Kout) true),
      ∃ B : ASDReference.BoundaryConnections (K := Kout), B false = A ∧ B true = Aout) ∧
    let T := minimalHessian K hν z₀ A.val A.property.1 A.property.2;
    let L := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K (ν : ℝ);
    let cartan := referenceStabilizerH K hν z₀;
    T.adjoint = T ∧
    maximalHessian K hν z₀ A.val A.property.1 A.property.2 = T ∧
    IsCompactOperator (nativeGraphValue K hν z₀ A.val A.property.1 A.property.2) ∧
    (∀ u v : L, (u, v) ∈ T.graph ↔ (u, v) ∈ nativeWeakHessianGraph K hν z₀ A.val A.property.1 A.property.2) ∧
    cartan ≠ 0 ∧
    (∃ h : cartan ∈ T.domain, T ⟨cartan, h⟩ = 0) ∧
    (let mu := patchedConeMeasure K (ν : ℝ);
      let EndR := Lp SU2HilbertTrace.HilbertSU2 2 mu;
      ∃ fCartan : EndR,
        (fun p : Complement K => fCartan p) =ᵐ[mu] (fun _ => referenceColor) ∧
        fCartan ≠ 0 ∧
        ∀ (iota : EndR →ₗᵢ[ℝ] L),
          (∀ f : EndR, (fun p : Complement K => iota f p) =ᵐ[mu]
            fun p => FixedCone.zeroFormInclusion (f p)) →
          iota fCartan = cartan ∧
          ∀ f : EndR, (iota f,0) ∈ T.graph ↔ ∃ a : ℝ, f = a • fCartan) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ u : T.domain,
        (∀ z : T.domain, T z = 0 → inner ℝ (u : L) (z : L) = 0) →
        η * ‖(u : L)‖ ≤ ‖T u‖) ∧
      (∀ cap : ℝ, 0 < cap →
        let δ := min (η / 4) (cap / 2);
        0 < δ ∧ δ < η / 2 ∧ δ < cap)


:= by
  intro Kout ν hν ell z₀ a b omega ha hab hb hInterval hThreshold hFrequency K zeta
  obtain ⟨A,hNonzero,hValue,hFlat,hNormal,hFamily,hSelf,hMax,hCompact,hWeak,hNe,hZero,hGap⟩ :=
    S3OriginalIncomingMeridionalHessianSupply.the_original_round_incoming_connection_supplies_its_actual_end_hessian_and_weight
      Kout ν hν ell z₀ a b omega ha hab hb hInterval hThreshold hFrequency
  refine ⟨A,hNonzero,hValue,hFlat,hNormal,hFamily,hSelf,hMax,hCompact,hWeak,hNe,hZero,?_,hGap⟩
  run_tac liftM (recordBoundary "SAME_B704_INCOMING_CONNECTION_HESSIAN_AND_GAP")
  let complexNormal (p : EuclideanSpace ℝ (Fin 4)) : ℂ := (p 2 : ℂ) + (p 3 : ℂ) * Complex.I
  let sphereZeta (p : S3) : ℂ := complexNormal p.val
  let phase (s : Circle) : ℂ := complexNormal (KnotHolonomy.Family.KnotNormalFrame.unitNormal K s)
  obtain ⟨hRoundSmooth,_,hPhaseSmooth,hUnitPhase,hTube,_⟩ :=
    S3ActualIncomingUnknotComplexCoordinate.the_original_round_incoming_unknot_has_the_positive_complex_normal_and_its_actual_tube_phase
  have hPhaseNonzero (s : Circle) : phase s ≠ 0 := by
    intro hz
    have hnorm : ‖phase s‖ = 1 := (hUnitPhase s).1
    rw [hz,norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hBoundary :=
    NativeMeridianArgumentOriginalBoundaryCollar.the_same_meridian_argument_has_the_original_native_and_compatible_boundary_forms
      K sphereZeta phase hRoundSmooth hPhaseSmooth hPhaseNonzero hNonzero
      (fun s v => (hTube s v).1) omega A hValue
  let r := innerRadius K / 2
  have hr : 0 < r := half_pos (innerRadius_pos K)
  have hinner : r < innerRadius K := half_lt_self (innerRadius_pos K)
  have hrR : r < tubeRadius K := by
    have hRad := tubeRadius_pos K
    dsimp [r,innerRadius]
    linarith
  let s : Circle := 1
  let base := meridianCurve K r hr hrR s 0
  have hOmega : 0 < omega := ha.trans_le hInterval.1
  have hUpper : omega < 1 / 2 := hInterval.2.trans_lt hb
  have hDiag (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      ∃ c : ℝ, A.val p v = c • KnotHolonomy.Analysis.SU2AngularConnection.H := ⟨_,hValue p v⟩
  have hInv :=
    (OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants.the_same_diagonal_boundary_has_actual_meridional_cartan_invariants
      K omega hOmega hUpper A hFlat _ hBoundary.2.1 hDiag r hr hrR hinner s).2.2
  run_tac liftM (recordBoundary "SAME_POSITIVE_MERIDIAN_AND_CARTAN_INVARIANTS")
  exact actual_cartan_scalar_read K hν z₀ _ hNe
    (physical_scalar_kernel_is_the_reference_span K hν z₀ A hFlat base hInv hNe hZero)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRoundIncomingScalarKernelIsExactlyItsPhysicalCartanLine
