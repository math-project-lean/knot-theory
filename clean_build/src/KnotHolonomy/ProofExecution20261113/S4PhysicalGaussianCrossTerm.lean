import KnotHolonomy.ProofExecution20261113.S4NativePhysicalGaussianRadialTransport
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCrossTerm

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B665:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b8f0d77b1b26_B665_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B665" then
    IO.FS.withFile "B665_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "BEGIN"

private theorem fixed_slice_eval_derivative
    {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Q : E × E → M) (L : M →L[ℝ] P) {z : E × E} (hQ : DifferentiableAt ℝ Q z) (v : E) :
    fderiv ℝ (fun x => L (Q (x,z.2))) z.1 v = L (fderiv ℝ Q z (v,0)) := by
  have hSlice : HasFDerivAt (fun x : E => (x,z.2)) (ContinuousLinearMap.inl ℝ E E) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hComp := L.hasFDerivAt.comp z.1 (hQ.hasFDerivAt.comp z.1 hSlice)
  exact congrArg (fun d : E →L[ℝ] P => d v) hComp.fderiv

private abbrev Joint4 := E4 × E4
private abbrev Coord4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev ChiralPair := WithLp 2 (Coord4 × Coord4)
private abbrev Rank8 := EuclideanSpace ℂ (Fin 8)
private abbrev RankOp := Rank8 →L[ℂ] Rank8

private def evalRank (q : Rank8) : RankOp →L[ℂ] Rank8 :=
  ContinuousLinearMap.apply ℂ Rank8 (E := Rank8) q

private theorem smooth_on_left_slice
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Joint4} {V : Set E4} (y : E4) {Q : Joint4 → F}
    (hQ : ContDiffOn ℝ ∞ Q Ω) (hV : MapsTo (fun x => (x,y)) V Ω) :
    ContDiffOn ℝ ∞ (fun x => Q (x,y)) V :=
  hQ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hV

private def normalGammaValue (γP γM : Fin 4 → (Fin 2 × Fin 2) → E4 → Coord4)
    (h x : E4) (v : ChiralPair) : ChiralPair :=
  WithLp.toLp 2
    (∑ k : Fin 4, h k • (∑ j : Fin 2 × Fin 2, (WithLp.ofLp v).1 j • γP k j x),
     ∑ k : Fin 4, h k • (∑ j : Fin 2 × Fin 2, (WithLp.ofLp v).2 j • γM k j x))

private theorem derivative_on_same_inverse_slice
    {Ba Y : Set E4} (hBa : IsOpen Ba) (F : Joint4 → E4) (Linv : Joint4 → Joint4)
    (hLeft : ∀ z ∈ Ba ×ˢ Y, Linv (F z, z.2) = z)
    (Q : Joint4 → RankOp) (eval : RankOp →L[ℝ] ChiralPair)
    (z : Joint4) (hz : z ∈ Ba ×ˢ Y) (hQ : DifferentiableAt ℝ Q z) :
    fderiv ℝ ((fun x : E4 => eval (Q (Linv (x,z.2)))) ∘ fun x : E4 => F (x,z.2)) z.1 z.1 =
      eval (fderiv ℝ Q z (z.1, (0 : E4))) := by
  have hGerm :
      ((fun x : E4 => eval (Q (Linv (x,z.2)))) ∘ fun x : E4 => F (x,z.2)) =ᶠ[𝓝 z.1]
        (fun x : E4 => eval (Q (x,z.2))) := by
    filter_upwards [hBa.mem_nhds hz.1] with x hx
    change eval (Q (Linv (F (x,z.2),z.2))) = eval (Q (x,z.2))
    rw [hLeft (x,z.2) ⟨hx,hz.2⟩]
  rw [hGerm.fderiv_eq]
  exact fixed_slice_eval_derivative Q eval hQ z.1

private theorem inverse_rank_radial_value
    (Xi : ChiralPair ≃ₗᵢ[ℂ] Rank8) (Γ Q : RankOp) (q : Rank8) (g : ChiralPair)
    (h : Γ (Q q) = Xi g) :
    g = Xi.symm ((Γ * Q) q) := by
  apply Xi.injective
  exact h.symm.trans (Xi.apply_symm_apply ((Γ * Q) q)).symm

private def sliceTransportLaw
    (symbol : E4 → ChiralPair → ChiralPair)
    (D : (E4 → ChiralPair) → E4 → ChiralPair)
    (connection : E4 → E4 → ChiralPair → ChiralPair) (δ : E4 → ℝ)
    (ψ : E4 → ChiralPair) (x : E4) (F : E4 → E4) : Prop :=
  let y := F x
  let cross := symbol y (D ψ y) + D (fun t => symbol t (ψ t)) y;
  -((2 : ℝ) • ψ y + cross) =
    fderiv ℝ (ψ ∘ F) x x + connection (fderiv ℝ F x x) y (ψ y) + δ x • ψ y

private theorem sliceTransport_to_equal_map
    (symbol : E4 → ChiralPair → ChiralPair)
    (D : (E4 → ChiralPair) → E4 → ChiralPair)
    (connection : E4 → E4 → ChiralPair → ChiralPair) (δ : E4 → ℝ)
    (ψ : E4 → ChiralPair) (x : E4) {F₀ F : E4 → E4} (hF : F₀ = F)
    (hTransport : sliceTransportLaw symbol D connection δ ψ x F₀) :
    sliceTransportLaw symbol D connection δ ψ x F :=
  hF ▸ hTransport

private theorem rank_cross_readout
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (eval : RankOp →L[ℝ] ChiralPair) (read : ChiralPair →L[ℂ] F)
    (s : ℝ) (q dq cq : RankOp) (u du c cross : ChiralPair) (physicalCross : F)
    (hu : u = eval q) (hdu : du = eval dq) (hc : c = eval cq)
    (hTransport : -((2 : ℝ) • u + cross) = du + c + s • u)
    (hPhysical : physicalCross = read cross) :
    -((2 : ℝ) • read u + physicalCross) = read (eval (dq + cq + s • q)) := by
  calc
    _ = read (-((2 : ℝ) • u + cross)) := by
      rw [hPhysical, map_neg, map_add, read.map_smul_of_tower (2 : ℝ) u]
    _ = read (du + c + s • u) := congrArg read hTransport
    _ = _ := by
      rw [hu, hdu, hc]
      exact congrArg read (by simp only [map_add, map_smul])

run_cmd recordBoundary "EXACT_FINITE_READOUT_AND_LEFT_SLICE_GERM"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
private theorem actual_transport_of_same_normal_slice :
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      ∀ (p₀ : S4) (e₀ : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E5))ᗮ) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
      let Bnormal := Metric.ball (0 : E4) ρ
      let d := fun q : S4 => InnerProductGeometry.angle (p₀ : E5) (q : E5)
      let Cap := {q : S4 | d q < ρ}
      let V := p ⁻¹' Cap
      Cap ⊆ Set.range p → V ⊆ O →
      let φ := fun x : E4 => (d (p x)) ^ 2 / 4
      let W := fun q : S4 =>
        -((2 * Real.sinc (d q))⁻¹) • S4NativeProjectedConnection.tangentProjection q (p₀ : E5)
      let J := fun v : E4 => Real.sinc ‖v‖ ^ 3
      let M := fun (x : E4) (v : Pair) =>
        let w := WithLp.ofLp v
        (WithLp.toLp 2
          (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac true i x w.2,
           ∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac false i x w.1) : Pair)
      ∀ (N : E4 → S4),
        (∀ x : E4, (N x : E5) =
          Real.cos ‖x‖ • (p₀ : E5) +
            Real.sinc ‖x‖ • ((e₀ x : (ℝ ∙ (p₀ : E5))ᗮ) : E5)) →
        let read := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
          else RoundS4CyclicGeometry.chartZeroOPH q
        let F := fun x : E4 => read (N x)
        let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
        ∀ (ψ : E4 → Pair), ContDiffOn ℝ ∞ ψ V → ∀ x ∈ Bnormal,
          sliceTransportLaw M Dloc (normalGammaValue γP γM) δ ψ x F := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c Uplus Uminus p O B C CM Pair Y gInv
    cp cm coordP coordM DP DM γP γM Ac Bc hAcValue hBcValue act Dloc
    p₀ e₀ ρ hρ hHalf Bnormal d Cap V hCapRange hCapO φ W J M N hN read F δ ψ hψ x hx
  obtain ⟨Ns, hNs, _, _, _, _, _, hLaw⟩ :=
    S4NativePhysicalGaussianRadialTransport.native_gaussian_clifford_cross_term_is_the_exact_physical_radial_transport
      E A hA hC hMetric a b c Ac Bc hAcValue hBcValue p₀ e₀ ρ hρ hHalf hCapRange hCapO
  have hNsEq : Ns = N := funext fun t => Subtype.ext ((hNs t).trans (hN t).symm)
  have hFs : (fun t : E4 => read (Ns t)) = F :=
    congrArg (fun g : E4 → S4 => fun t : E4 => read (g t)) hNsEq
  have hPoint : sliceTransportLaw M Dloc (normalGammaValue γP γM) δ ψ x
      (fun t : E4 => read (Ns t)) :=
    hLaw ψ hψ x hx
  exact sliceTransport_to_equal_map M Dloc (normalGammaValue γP γM) δ ψ x hFs hPoint

run_cmd recordBoundary "OPAQUE_SAME_FIXED_CENTRE_B654_PARENT"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem actual_projected_gaussian_cross_term_is_the_same_radial_transport :
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ n : ℕ,
    let Famb := EuclideanSpace ℂ (Fin (n+n))
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let F₈ := EuclideanSpace ℂ (Fin 8)
      let M₈ := F₈ →L[ℂ] F₈
      let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
        (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
      let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
      let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
      let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let Z := E4 × E4
      let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
      let normalValue := fun (z : Z) =>
        Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
      let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q
      let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
      let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
      let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
      ∀ (r : ℝ), 0 < r → r < Real.pi / 2 → ∀ (Y : Set E4), IsOpen Y →
      let Ba := Metric.ball (0 : E4) r
      let Ω := Ba ×ˢ Y
      ∀ (N : Z → S4), (∀ z : Z, (N z : E5) = normalValue z) →
      let F := fun z : Z => physicalRead (N z)
      let S := fun z : Z => (F z,z.2)
      let V := S '' Ω
      IsOpen V →
      V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} →
      (∀ y ∈ Y,
        let cap := {q : S4 | InnerProductGeometry.angle (p y : E5) (q : E5) < r}
        (∃ e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p y : E5))ᗮ,
          ∀ x : E4, ((e x : (ℝ ∙ (p y : E5))ᗮ) : E5) = normRead y x) ∧
        cap ⊆ Set.range p ∧ p ⁻¹' cap ⊆ O) →
      (∀ z ∈ Ω, ∀ u : E4,
        fderiv ℝ (fun x : E4 => F (x,z.2)) z.1 u = fderiv ℝ F z (u,(0 : E4))) →
      ∀ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈),
        ContDiffOn ℝ ∞ Linv V →
        (∀ z ∈ Ω, Linv (S z) = z) →
        (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) →
        (∀ z ∈ Ω, ∀ u : Pair,
          let v := WithLp.ofLp u
          let h := fderiv ℝ F z (z.1, (0 : E4))
          (∑ i : Fin 4, z.1 i • Γ i z) (Xi u) = Xi (WithLp.toLp 2
            (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
             ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) →
        let T := fun (Q : Z → M₈) (z : Z) =>
          fderiv ℝ Q z (z.1, (0 : E4)) + (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
        let kernel := fun (Q : Z → M₈) (w : Z) =>
          (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
        let symbol := fun (f : E4 → ℝ) (x : E4) (u : Pair) =>
          (WithLp.toLp 2
            (∑ i : Fin 4, fderiv ℝ f x (S4StereographicMetric.basis i) • Ac true i x (WithLp.ofLp u).2,
             ∑ i : Fin 4, fderiv ℝ f x (S4StereographicMetric.basis i) • Ac false i x (WithLp.ofLp u).1) : Pair)
        let Kp := fun (f : E4 → ℝ) (x : E4) (v : Famb) => G x (symbol f x (H x v))
        (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ (f : E4 → ℝ) (w : Z), w ∈ V → ∀ v : Famb,
          let col := fun x : E4 => kernel Q (x,w.2) v
          let ψ := fun x : E4 => Xi.symm (Q (Linv (x,w.2)) (Xi (H w.2 v)))
          Kp f w.1 (Dp col w.1) + Dp (fun x => Kp f x (col x)) w.1 =
            G w.1 (symbol f w.1 (Dloc ψ w.1) + Dloc (fun x => symbol f x (ψ x)) w.1)) →
        ∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
          let f := fun x : E4 => φ (x,w.2)
          let col := fun x : E4 => kernel Q (x,w.2) v;
          -((2 : ℝ) • col w.1 +
            (Kp f w.1 (Dp col w.1) + Dp (fun x => Kp f x (col x)) w.1)) =
            kernel (T Q) w v := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric n Famb a b c Uplus Uminus p O B C CM Pair Yvec gInv
    cp cm coordP coordM DP DM γP γM Ac Bc hAcValue hBcValue G H act Dloc Dp
    F₈ M₈ idx Xi Xiₗ Xiᵢ Z normRead normalValue physicalRead J δ φ
    r hr hrHalf Y hY Ba Ω N hN F S V hV hVcap hCaps hSlice Linv Γ hI hLeft hRight
    hΓRadial T kernel symbol Kp hProjectedCross Q hQ w hw v
  obtain ⟨z,hz,rfl⟩ := hw
  intro f col
  let y := z.2
  have hy : y ∈ Y := hz.2
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  let cap : Set S4 := {q : S4 | InnerProductGeometry.angle (p y : E5) (q : E5) < r}
  let Ucap : Set E4 := p ⁻¹' cap
  obtain ⟨⟨e, he⟩, hCapRange, hCapO⟩ := hCaps y hy
  let q : F₈ := Xi (H y v)
  let eval : M₈ →L[ℝ] Pair := (Xiᵢ.comp (evalRank q)).restrictScalars ℝ
  let ψ (x : E4) : Pair := eval (Q (Linv (x,y)))
  have hIntoV : MapsTo (fun x : E4 => (x,y)) Ucap V := by
    intro x hx
    change (x,y) ∈ V
    rw [hVcap]
    exact ⟨hy,hx⟩
  have hInvV : MapsTo Linv V Ω := fun w hw => (hRight w hw).1
  have hQInv : ContDiffOn ℝ ∞ (fun w : Z => Q (Linv w)) V := hQ.comp hI hInvV
  have hψ : ContDiffOn ℝ ∞ ψ Ucap :=
    eval.contDiff.comp_contDiffOn (smooth_on_left_slice y hQInv hIntoV)
  have hSliceValue (x : E4) : (N (x,y) : E5) =
      Real.cos ‖x‖ • (p y : E5) + Real.sinc ‖x‖ • ((e x : (ℝ ∙ (p y : E5))ᗮ) : E5) := by
    rw [hN (x,y), he x]
  have hNative :
      sliceTransportLaw (symbol f) Dloc (normalGammaValue γP γM) δ ψ z.1 (fun x => F (x,y)) :=
    actual_transport_of_same_normal_slice E A hA hC hMetric a b c Ac Bc hAcValue hBcValue
      (p y) e r hr hrHalf hCapRange hCapO (fun x => N (x,y)) hSliceValue ψ hψ z.1 hz.1
  run_tac do liftM (recordBoundary "ACTUAL_B654_SAME_AMBIENT_NORMAL_AND_FIXED_POINT")
  have hxψ : ψ (F z) = eval (Q z) := by
    change eval (Q (Linv (S z))) = eval (Q z)
    rw [hLeft z hz]
  have hQat : DifferentiableAt ℝ Q z :=
    (hQ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hDeriv : fderiv ℝ (ψ ∘ fun x : E4 => F (x,y)) z.1 z.1 =
      eval (fderiv ℝ Q z (z.1, (0 : E4))) :=
    derivative_on_same_inverse_slice Metric.isOpen_ball F Linv hLeft Q eval z hz hQat
  let Rz : M₈ := ∑ i : Fin 4, z.1 i • Γ i z
  let Df := fderiv ℝ F z (z.1, (0 : E4))
  have hXiv : Xi (ψ (F z)) = Q z q := by
    rw [hxψ]
    exact Xi.apply_symm_apply (Q z q)
  have hΓPair : normalGammaValue γP γM Df (F z) (ψ (F z)) = eval (Rz * Q z) :=
    inverse_rank_radial_value Xi Rz (Q z) q _ <|
      (congrArg Rz hXiv).symm.trans (hΓRadial z hz (ψ (F z)))
  let crossPair : Pair :=
    symbol f (F z) (Dloc ψ (F z)) + Dloc (fun x => symbol f x (ψ x)) (F z)
  have hNormal :
      -((2 : ℝ) • ψ (F z) + crossPair) =
        fderiv ℝ (ψ ∘ fun x : E4 => F (x,y)) z.1 z.1 +
          normalGammaValue γP γM Df (F z) (ψ (F z)) + δ z.1 • ψ (F z) := by
    change -((2 : ℝ) • ψ (F z) + crossPair) =
      fderiv ℝ (ψ ∘ fun x : E4 => F (x,y)) z.1 z.1 +
        normalGammaValue γP γM (fderiv ℝ (fun x : E4 => F (x,y)) z.1 z.1) (F z) (ψ (F z)) +
          δ z.1 • ψ (F z) at hNative
    rwa [hSlice z hz z.1] at hNative
  have hCross := hProjectedCross Q hQ f (S z) ⟨z,hz,rfl⟩ v
  change Kp f (F z) (Dp col (F z)) + Dp (fun x => Kp f x (col x)) (F z) =
    G (F z) crossPair at hCross
  run_tac do liftM (recordBoundary "ORIGINAL_PHYSICAL_PROJECTED_CROSS_AT_THE_SAME_POINT")
  change -((2 : ℝ) • G (F z) (ψ (F z)) +
    (Kp f (F z) (Dp col (F z)) + Dp (fun x => Kp f x (col x)) (F z))) =
    G (F z) (eval (T Q (Linv (S z))))
  rw [hLeft z hz]
  exact rank_cross_readout eval (G (F z)) (δ z.1) (Q z)
    (fderiv ℝ Q z (z.1, (0 : E4))) (Rz * Q z)
    (ψ (F z)) (fderiv ℝ (ψ ∘ fun x : E4 => F (x,y)) z.1 z.1)
    (normalGammaValue γP γM Df (F z) (ψ (F z))) crossPair
    (Kp f (F z) (Dp col (F z)) + Dp (fun x => Kp f x (col x)) (F z))
    hxψ hDeriv hΓPair hNormal hCross

run_cmd recordBoundary "SAME_NATIVE_GAUSSIAN_CROSS_SIGN_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCrossTerm
