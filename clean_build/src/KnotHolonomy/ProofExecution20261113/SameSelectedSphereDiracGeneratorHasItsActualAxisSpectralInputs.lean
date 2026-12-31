import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereDeckSuppliesItsActualAxialSpectralInputs
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereGeneratorSuppliesItsActualDiracGeometricInput

noncomputable section
open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Manifold TensorProduct
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles (NativePlus NativeMinus)
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts (TwistedPlus TwistedMinus TensorModel)
open KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator
  (SameSelectedTwistedSpinGeneratorResults)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup actualFiniteDeckLift)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs

set_option linter.unusedVariables false in
def ExpectedWholeB2509 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν], 0 < 2 * ell → 2 * ell < ν →
  ∀ (Zr : VectorBundleCore ℝ S4 ASDSectors.SU2Model Bool)
    (Zc : VectorBundleCore ℂ S4 ASDSectors.SU2Model Bool)
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Δ : ASDSectors.SU2Model [⋀^Fin 2]→L[ℂ] ℂ),
    Zr.toFiberBundleCore = Zc.toFiberBundleCore →
    N.Fiber = Zr.Fiber →
    HEq N.totalTopology Zr.toTopologicalSpace →
    HEq N.fiberBundle Zr.fiberBundle →
    HEq N.complexVectorBundle Zc.vectorBundle →
    (∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
    (∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
    (∀ p, HEq (N.determinant p) Δ) →
    (∀ v w : ASDSectors.SU2Model, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
    (∀ (i j : Bool) (p : S4), p ∈ Zc.baseSet i → p ∈ Zc.baseSet j →
      ∀ v w : ASDSectors.SU2Model,
        Δ ![Zc.coordChange i j p v, Zc.coordChange i j p w] = Δ ![v,w]) →
    let θ := 2 * Real.pi / (ν : ℝ)
    let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
    let move := fun d (p : S4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    ∀ (read : ∀ i p, p ∈ Zc.baseSet i → N.Fiber p ≃L[ℂ] ASDSectors.SU2Model)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
    (∀ d i p, p ∈ Zc.baseSet i ↔ move d p ∈ Zc.baseSet i) →
    (∀ d i p (hp : p ∈ Zc.baseSet i) (hm : move d p ∈ Zc.baseSet i) v,
      read i (move d p) hm (lift d p v) =
        Matrix.toEuclideanLin (actualFiniteDeckLift ν ell d : Matrix2) (read i p hp v)) →
    let rotate := RoundS4CyclicGeometry.sphereRotate θ
    ∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber),
      let F := ASDSectors.SU2Model
      let determinantLeibniz :=
        ∀ (σ τ : (p : S4) → N.Fiber p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p)) →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (τ p)) →
          ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            mvfderiv (𝓡 4) (fun q => N.determinant q ![σ q, τ q]) p v =
              N.determinant p ![A σ p v, τ p] + N.determinant p ![σ p, A τ p v]
      determinantLeibniz →
      ∀ hGen : move gen = rotate,
        let SmoothFund := fun σ : (p : S4) → N.Fiber p =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' F p (σ p))
        (∀ (g : DeckGroup ν) (σ : (p : S4) → N.Fiber p), SmoothFund σ →
          ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
            (∀ p, t (move g p) = lift g p (σ p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A t (move g p) (mfderiv (𝓡 4) (𝓡 4) (move g) p v) = lift g p (A σ p v)) →
        SameSelectedTwistedSpinGeneratorResults N ν move lift →
        ∃ (d : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p))
          (P : (p : S4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (rotate p))
          (M : (p : S4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (rotate p)),
          let D := fun q : Bundle.TotalSpace F N.Fiber =>
            Bundle.TotalSpace.mk' F (rotate q.proj) (d q.proj q.snd)
          let TP := fun z : Bundle.TotalSpace TensorModel (TwistedPlus N) =>
            Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (P z.proj z.snd)
          let TM := fun z : Bundle.TotalSpace TensorModel (TwistedMinus N) =>
            Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (M z.proj z.snd)
          (∀ (p : S4) (x : N.Fiber p), d p x =
            cast (congrArg N.Fiber (congrFun hGen p)) (lift gen p x)) ∧
          ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ D ∧
          D^[ν] = id ∧
          (∀ (σ : (p : S4) → N.Fiber p), SmoothFund σ →
            ∃ tR : (p : S4) → N.Fiber p, SmoothFund tR ∧
              (∀ p, tR (rotate p) = d p (σ p)) ∧
              ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
                A tR (rotate p) (mfderiv (𝓡 4) (𝓡 4) rotate p v) = d p (A σ p v)) ∧
          (∀ (p : S4) (z : NativePlus p) (x : N.Fiber p),
            P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) ∧
          (∀ (p : S4) (z : NativeMinus p) (x : N.Fiber p),
            M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) ∧
          (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          TP^[2 * ν] = id ∧ TM^[2 * ν] = id ∧
          (∀ p, HEq (d p) (lift gen p)) ∧
          determinantLeibniz ∧
      (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) ∧
      (∀ a : S4,
        let chart := S4LocalTwistedCharts.fundamentalChart N a
        ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
          N.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
            v 0 * w 1 - v 1 * w 0) ∧
      let AxisGeom := ↥RoundS4CyclicGeometry.axis
      let fixedDeck : (p : AxisGeom) → N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber (p : S4) :=
        fun p => Eq.mp
          (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y)
            (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
          (d (p : S4))
      let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
      let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
      ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
        fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1

private theorem nativeLiftHeqOfCast
    {N : ASDSectors.NativeSU2Bundle.{0} S4} {p q r : S4} (h : q = r)
    (original : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q)
    (transported : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber r)
    (hApply : ∀ x, transported x = cast (congrArg N.Fiber h) (original x)) :
    HEq transported original := by
  cases h
  exact heq_of_eq (LinearIsometryEquiv.ext hApply)

set_option maxHeartbeats 1200000 in
theorem the_same_selected_sphere_dirac_generator_has_its_actual_axis_spectral_inputs :
    ExpectedWholeB2509 := by
  unfold ExpectedWholeB2509
  intro ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
    hNorm hInner hDetEq hDetModel hTransition θ deckAngle move gen read lift hStable hRead
    rotate A F determinantLeibniz hDetLeibniz hGen SmoothFund hTransport hSelected
  have hν : 0 < ν := hPos.trans hLess
  have hDirac :=
    OriginalSelectedSphereGeneratorSuppliesItsActualDiracGeometricInput.the_original_selected_sphere_generator_supplies_its_actual_dirac_geometric_input
      N ν hν A move lift hGen hTransport hSelected
  have hAxial :=
    @OriginalSelectedSphereDeckSuppliesItsActualAxialSpectralInputs.the_same_selected_sphere_deck_supplies_its_actual_axial_spectral_inputs
      ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
      hNorm hInner hDetEq hDetModel hTransition read lift hStable hRead
  obtain ⟨d, P, M, hd, hSmooth, hPower, hConnection, hPlus, hMinus,
    hPlusPower, hMinusPower, hPlusOrder, hMinusOrder⟩ := hDirac
  obtain ⟨liftGen, hLiftSame, hTangent, hDet, hEigen⟩ := hAxial
  have hdSame (p : S4) : HEq (d p) (lift gen p) :=
    nativeLiftHeqOfCast (N := N) (congrFun hGen p) (lift gen p) (d p) (hd p)
  have hdLiftGen (p : S4) : d p = liftGen p :=
    eq_of_heq ((hdSame p).trans (hLiftSame p).symm)
  refine ⟨d, P, M, hd, hSmooth, hPower, hConnection, hPlus, hMinus,
    hPlusPower, hMinusPower, hPlusOrder, hMinusOrder, hdSame, hDetLeibniz, hTangent, hDet, ?_⟩
  intro AxisGeom fixedDeck eigFirst eigOther p
  dsimp only [fixedDeck]
  rw [hdLiftGen (p : S4)]
  exact hEigen p

end KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs
