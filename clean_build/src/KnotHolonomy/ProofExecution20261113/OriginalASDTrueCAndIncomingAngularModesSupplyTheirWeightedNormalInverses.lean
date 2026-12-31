import KnotHolonomy.ProofExecution20261113.OriginalASDBothAngularScalarEndsSupplyTheSameComplexModeSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses

universe u

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1125:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev ModeSpace := lp (fun _ : ℕ => ℂ) 2
private abbrev ModeTime := Lp (α := ℝ) ModeSpace 2 (volume : Measure ℝ)

section SameEndForm

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

private theorem minimal_hessian_eq_of_form_eq (K : Representative)
    {ν : ℝ} (hν : 0 < ν) (z₀ : Circle)
    (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (ha : ∀ p v, A p v ∈ su2) (ha' : ∀ p v, A' p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
    (h : A = A') :
    minimalHessian K hν z₀ A ha hreg = minimalHessian K hν z₀ A' ha' hreg' := by
  subst A'
  rfl

end SameEndForm

private theorem positive_outgoing_modes
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (eb : HilbertBasis ℕ ℂ ModeSpace) (read : ModeSpace ≃ₗᵢ[ℝ] WithLp 2 (L × L))
    (freq : ℕ → ℝ) (TB : ModeSpace →ₗ.[ℂ] ModeSpace)
    (squared : L → L → Prop)
    (hTrivial : ∀ x : L, squared x 0 → x = 0)
    (hPhysical : ∀ x y : ModeSpace, (x,y) ∈ TB.graph ↔
      squared (read x).fst (read y).fst ∧ squared (read x).snd (read y).snd)
    (hNonneg : ∀ j, 0 ≤ freq j)
    (hMode : ∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) :
    ∀ j, 0 < freq j := by
  intro j
  apply lt_of_le_of_ne (hNonneg j)
  intro hZero
  have hCast : (freq j : ℂ) = 0 := by exact_mod_cast hZero.symm
  have hMem : (eb j,(0 : ModeSpace)) ∈ TB.graph := by
    simpa only [hCast, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul] using hMode j
  obtain ⟨hRe, hIm⟩ := (hPhysical (eb j) 0).mp hMem
  rw [map_zero] at hRe hIm
  have hre : (read (eb j)).fst = 0 := hTrivial _ hRe
  have him : (read (eb j)).snd = 0 := hTrivial _ hIm
  have hRead : read (eb j) = 0 := by
    apply WithLp.ofLp_injective
    exact Prod.ext hre him
  have hEz := read.injective (hRead.trans (map_zero read).symm)
  have hUnit := eb.orthonormal.norm_eq_one j
  rw [hEz, norm_zero] at hUnit
  exact (zero_ne_one (α := ℝ)) hUnit

run_cmd recordBoundary "OUTGOING_ZERO_MODE_EXCLUDED"

set_option maxHeartbeats 2000000 in
private theorem same_weights_have_reciprocal_normals
    (eb : HilbertBasis ℕ ℂ ModeSpace) (freq : Bool → ℕ → ℝ)
    (γ δ : ℝ) (hδ : 0 < δ) (hδγ : δ < γ)
    (hgap : ∀ e j, γ ≤ freq e j ∨ (e = false ∧ freq e j = 0)) :
    let F := scalarFourierModes eb;
    ∃ read B R : Bool → ModeTime →L[ℂ] ModeTime,
      (∀ e x, (fun q => F x q) =ᵐ[ScalarModeMeasure]
        fun q => (normalWeight freq e q : ℂ) * F (read e x) q) ∧
      (∀ e x, (fun q => F (B e x) q) =ᵐ[ScalarModeMeasure]
        fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) * F x q) ∧
      (∀ e, (R e).comp (B e) = ContinuousLinearMap.id ℂ ModeTime ∧
        (B e).comp (R e) = ContinuousLinearMap.id ℂ ModeTime) ∧
      (∀ e f, (fun q => F (R e f) q) =ᵐ[ScalarModeMeasure]
        fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F f q) ∧
      (∀ e u y, modalCompactWeakNormal eb (freq e) (normalShift δ e) u y ↔
        read e (R e y) = u) ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) ∧
        (∀ e, ‖R e‖ ≤ C) := by
  intro F
  obtain ⟨read, B, _, hRead, hB, _, _, _⟩ :=
    normalizedScalarNormalFactors (fun _ => F) δ γ hδ hδγ freq hgap
  let FI := (Lp.fourierTransformₗᵢ ℝ ModeSpace).trans (jointModeEquiv eb)
  have hFNorm : ‖F.toContinuousLinearMap‖ ≤ 1 :=
    FI.toLinearIsometry.norm_toContinuousLinearMap_le
  have hFSymNorm : ‖F.symm.toContinuousLinearMap‖ ≤ 1 :=
    FI.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hInverse (e : Bool) :
      ∃ C > (0 : ℝ), (∀ q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) ∧
        ∃ R : ModeTime →L[ℂ] ModeTime,
          R.comp (B e) = ContinuousLinearMap.id ℂ ModeTime ∧
          (B e).comp R = ContinuousLinearMap.id ℂ ModeTime ∧
          (∀ f, (fun q => F (R f) q) =ᵐ[ScalarModeMeasure]
            fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F f q) ∧
          ‖R‖ ≤ C := by
    have ht : Measurable normalTimeFrequency := by unfold normalTimeFrequency; fun_prop
    have hf : Measurable (fun q : ℝ × ℕ => freq e q.2) :=
      (measurable_of_countable (freq e)).comp measurable_snd
    have h :=
      OriginalASDWeightedScalarGaugeQuotient.original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverse
        (ℝ × ℕ) ScalarModeMeasure ModeTime ModeTime e normalTimeFrequency (fun q => freq e q.2) γ δ
        ht hf hδ hδγ (fun q => hgap e q.2) F F (B e) (hB e)
    obtain ⟨C, hC, hEnvelope, R, hL, hR, hValue, hBound⟩ := h.2
    refine ⟨C, hC, hEnvelope, R, hL, hR, hValue, ?_⟩
    calc
      ‖R‖ ≤ ‖F.symm.toContinuousLinearMap‖ * C * ‖F.toContinuousLinearMap‖ := hBound
      _ ≤ 1 * C * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hFSymNorm hC.le)
        hFNorm (norm_nonneg _) (by positivity)
      _ = C := by rw [one_mul, mul_one]
  choose C hC hEnvelope R hLeft hRight hValue hNorm using hInverse
  let Cmax := max (C false) (C true)
  have hCmax : 0 < Cmax := (hC false).trans_le (le_max_left _ _)
  have hCe (e : Bool) : C e ≤ Cmax := by
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hEnv (e : Bool) (q : ℝ × ℕ) : normalWeight freq e q ≤ Cmax * ‖normalSymbol δ freq e q‖ :=
    (hEnvelope e q).trans (mul_le_mul_of_nonneg_right (hCe e) (norm_nonneg _))
  have hWeak := normalFactors_modalWeakGraph (fun _ => eb) δ freq read B R hRead hB hRight
    ⟨Cmax, hCmax, hEnv⟩
  refine ⟨read, B, R, hRead, hB, fun e => ⟨hLeft e, hRight e⟩, hValue, ?_,
    Cmax, hCmax, hEnv, fun e => (hNorm e).trans (hCe e)⟩
  intro e u y
  constructor
  · intro hu
    obtain ⟨x, hx, hBx⟩ := (hWeak e u y).mp hu
    have hRx : R e (B e x) = x := DFunLike.congr_fun (hLeft e) x
    rw [← hBx, hRx]
    exact hx
  · intro h
    exact (hWeak e u y).mpr ⟨R e y, h, DFunLike.congr_fun (hRight e) y⟩

run_cmd recordBoundary "ACTUAL_RECIPROCAL_NORMAL_GRAPHS_DONE"

set_option maxHeartbeats 3500000 in

theorem the_same_physical_angular_modes_supply_the_true_weighted_normal_inverses :
∀ (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m),
  let a := KnotHolonomy.Handoff20261011.birthTargetLowerResidue m;
  let b := KnotHolonomy.Handoff20261011.birthTargetUpperResidue m;
  0 < a → a < b → b < 1 / 2 → a < lambda.val →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * lambda.val = (ell : ℝ) →
    ∀ {disk : ImmersedDisk (SourceMarkedFamilyAlignment.sourceRepresentative m)}
      (S : ASDSetup.Raw.{u} disk ν lambda.val),
      ((S.boundary true).val :
        TangentMatrixForm (𝓡 3) (M := Complement (SourceMarkedFamilyAlignment.sourceRepresentative m))) =
        (SourceOriginalCollarGaugeNormalization.residueB m hm lambda).form →
      ASDReference.BoundaryNormalForm ν ell S.boundary → S.BoundaryIsFlat →
      ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
        let Kb := fun e : Bool => ASDGeometry.endKnot (K := SourceMarkedFamilyAlignment.sourceRepresentative m) e;
        let A := S.boundary;
        let baseVol := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
        let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (baseVol e);
        let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
        let H := fun e : Bool => minimalHessian (Kb e) hν (z₀ e) (A e).val
          (A e).property.1 (A e).property.2;
        let V := lp (fun _ : ℕ => ℂ) 2;
        ∃ (eb : HilbertBasis ℕ ℂ V)
          (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
          (freq : Bool → ℕ → ℝ)
          (ι : ∀ e : Bool, EndR e →ₗᵢ[ℝ] EndH e)
          (TB : Bool → V →ₗ.[ℂ] V),
          (∀ x : V, ∀ j : ℕ, eb.repr x j = x j) ∧
          (∀ e x, readScalar e ((Complex.I : ℂ) • x) =
            WithLp.toLp 2 (-(readScalar e x).snd,(readScalar e x).fst)) ∧
          (∀ e, (H e).adjoint = H e) ∧
          (∀ (e : Bool) (f : EndR e),
            (fun p => ι e f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) ∧
          (∀ e j, 0 ≤ freq e j) ∧
          (∀ (e : Bool) (C : ℝ), Set.Finite {j : ℕ | freq e j ≤ C}) ∧
          let squared := fun (e : Bool) (x y : EndR e) =>
            ∃ m : EndH e, (ι e x,m) ∈ (H e).graph ∧ (m,ι e y) ∈ (H e).graph;
          (∀ e (x : EndR e), squared e x 0 ↔ (ι e x,0) ∈ (H e).graph) ∧
          (∀ e x y, (x,y) ∈ (TB e).graph ↔
            squared e (readScalar e x).fst (readScalar e y).fst ∧
            squared e (readScalar e x).snd (readScalar e y).snd) ∧
          (∀ e x y, (x,y) ∈ (TB e).graph ↔
            ∀ j : ℕ, y j = ((freq e j : ℂ)^2) * x j) ∧
          (∀ e j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ (TB e).graph) ∧
          ∃ γ : ℝ, 0 < γ ∧
            (∀ e j, γ ≤ freq e j ∨ (e = false ∧ freq e j = 0)) ∧
            ∀ (δ : ℝ), 0 < δ → δ < γ →
              let Time := Lp (α := ℝ) V 2 (volume : Measure ℝ);
              let F := scalarFourierModes eb;
              ∃ read B R : Bool → Time →L[ℂ] Time,
                (∀ e x, (fun q => F x q) =ᵐ[ScalarModeMeasure]
                  fun q => (normalWeight freq e q : ℂ) * F (read e x) q) ∧
                (∀ e x, (fun q => F (B e x) q) =ᵐ[ScalarModeMeasure]
                  fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) * F x q) ∧
                (∀ e, (R e).comp (B e) = ContinuousLinearMap.id ℂ Time ∧
                  (B e).comp (R e) = ContinuousLinearMap.id ℂ Time) ∧
                (∀ e f, (fun q => F (R e f) q) =ᵐ[ScalarModeMeasure]
                  fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F f q) ∧
                (∀ e u y, modalCompactWeakNormal eb (freq e) (normalShift δ e) u y ↔
                  read e (R e y) = u) ∧
                ∃ C : ℝ, 0 < C ∧
                  (∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) ∧
                  (∀ e, ‖R e‖ ≤ C) := by
  intro m hm lambda a b ha hab hb hlo
  have hmem : lambda.val ∈ Icc a b := lambda.property
  obtain ⟨N₀, hN₀, hSupply⟩ :=
    OriginalASDBothAngularScalarEndsSupplyTheSameComplexModeSpace.the_actual_two_angular_scalar_squares_supply_the_common_complex_graph
      a b lambda.val ha hab hb hmem
  let threshold := max (1 / (b - a)) (1 / boundaryGap a b)
  obtain ⟨M, hM⟩ := exists_nat_gt threshold
  let N := max N₀ M
  have hN₀N : N₀ ≤ N := le_max_left _ _
  have hMN : M ≤ N := le_max_right _ _
  refine ⟨N, hN₀.trans_le hN₀N, ?_⟩
  intro ν hνN ell hCompat disk S hOut hNormal hFlat hν z₀ Kb A baseVol EndR EndH H V
  have hMν : (M : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hMN.trans hνN
  have hLarge : threshold < (ν : ℝ) := hM.trans_le hMν
  obtain ⟨eb, readScalar, freq, ι, TB, hEb, hImag, hSA, hι, hNonneg, hFinite,
      ⟨γ, hγ, hGap⟩, hZero, hGraph, hDiag, hMode⟩ :=
    hSupply ν (hN₀N.trans hνN) ell hCompat S hNormal hFlat hν z₀
  let C := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
  let HC := minimalHessian (SourceMarkedFamilyAlignment.sourceRepresentative m) hν (z₀ true)
    C.form C.mem_su2 C.smooth
  have hC := OriginalASDEndHessianCylinderParametrix.original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernel
    m hm ν hν hLarge (z₀ true) lambda hlo
  have hKernelC (x : EndH true) : (x,0) ∈ HC.graph ↔ x = 0 := hC.2.2.2.1 x
  have hHEq : H true = HC := minimal_hessian_eq_of_form_eq
    (SourceMarkedFamilyAlignment.sourceRepresentative m) hν (z₀ true)
    (A true).val C.form (A true).property.1 C.mem_su2 (A true).property.2 C.smooth hOut
  let squared (e : Bool) (x y : EndR e) :=
    ∃ w : EndH e, (ι e x,w) ∈ (H e).graph ∧ (w,ι e y) ∈ (H e).graph
  have hTriv (x : EndR true) (hx : squared true x 0) : x = 0 := by
    have hz := (hZero true x).mp hx
    have hzC : (ι true x,0) ∈ HC.graph :=
      Eq.mp (congrArg (fun T : EndH true →ₗ.[ℝ] EndH true => (ι true x,0) ∈ T.graph) hHEq) hz
    exact (ι true).injective (((hKernelC _).mp hzC).trans (map_zero _).symm)
  have hOutPos := positive_outgoing_modes eb (readScalar true) (freq true) (TB true)
    (squared true) hTriv (hGraph true) (hNonneg true) (hMode true)
  have hModes (e : Bool) (j : ℕ) : γ ≤ freq e j ∨ (e = false ∧ freq e j = 0) := by
    cases e
    · by_cases hp : 0 < freq false j
      · exact Or.inl (hGap false j hp)
      · exact Or.inr ⟨rfl, le_antisymm (le_of_not_gt hp) (hNonneg false j)⟩
    · exact Or.inl (hGap true j (hOutPos j))
  exact ⟨eb, readScalar, freq, ι, TB, hEb, hImag, hSA, hι, hNonneg, hFinite,
    hZero, hGraph, hDiag, hMode, γ, hγ, hModes,
    fun δ hδ hδγ => same_weights_have_reciprocal_normals eb freq γ δ hδ hδγ hModes⟩

run_cmd recordBoundary "SAME_PHYSICAL_MODES_AND_WEIGHTED_INVERSES_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses
