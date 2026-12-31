import KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs

noncomputable section

open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles (NativePlus NativeMinus)
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts (TwistedPlus TwistedMinus TensorModel)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup)
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereKeepsItsActualThreeGeneratorWitnesses

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace

set_option linter.unusedVariables false in
def ExpectedWholeB2533 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν)
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber),
    let θ := 2 * Real.pi / (ν : ℝ)
    let deckAngle := fun g : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd g).val : ℝ) / (ν : ℝ)
    let move := fun g (p : S4) => RoundS4CyclicGeometry.sphereRotate (deckAngle g) p
    let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
    let rotate := RoundS4CyclicGeometry.sphereRotate θ
    let F := ASDSectors.SU2Model
    let Fundamental := (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p)
    let Positive := (p : S4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (rotate p)
    let Negative := (p : S4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (rotate p)
    ∀ (lift : ∀ g p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move g p))
      (hGen hGen' : move gen = rotate) (d d' : Fundamental)
      (P P' : Positive) (M M' : Negative),
      let castRead := fun (hMove : move gen = rotate) (f : Fundamental) =>
        ∀ (p : S4) (x : N.Fiber p), f p x =
          cast (congrArg N.Fiber (congrFun hMove p)) (lift gen p x)
      let plusRead := fun (f : Fundamental) (fP : Positive) =>
        ∀ (p : S4) (z : NativePlus p) (x : N.Fiber p),
          fP p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] f p x
      let minusRead := fun (f : Fundamental) (fM : Negative) =>
        ∀ (p : S4) (z : NativeMinus p) (x : N.Fiber p),
          fM p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] f p x
      castRead hGen d → castRead hGen' d' →
      plusRead d P → plusRead d' P' → minusRead d M → minusRead d' M' →
      let D := fun (f : Fundamental) (q : Bundle.TotalSpace F N.Fiber) =>
        Bundle.TotalSpace.mk' F (rotate q.proj) (f q.proj q.snd)
      let TP := fun (fP : Positive) (z : Bundle.TotalSpace TensorModel (TwistedPlus N)) =>
        Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (fP z.proj z.snd)
      let TM := fun (fM : Negative) (z : Bundle.TotalSpace TensorModel (TwistedMinus N)) =>
        Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (fM z.proj z.snd)
      let SmoothFund := fun σ : (p : S4) → N.Fiber p =>
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p))
      let determinantLeibniz :=
        ∀ (σ τ : (p : S4) → N.Fiber p), SmoothFund σ → SmoothFund τ →
          ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            mvfderiv (𝓡 4) (fun q => N.determinant q ![σ q, τ q]) p v =
              N.determinant p ![A σ p v, τ p] + N.determinant p ![σ p, A τ p v]
      let AxisGeom := ↥RoundS4CyclicGeometry.axis
      let fixedDeck := fun (f : Fundamental) (p : AxisGeom) =>
        Eq.mp
          (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y)
            (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
          (f (p : S4))
      let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
      let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
      let isEigenBasis := fun (f : Fundamental)
          (p : AxisGeom) (e : Basis (Fin 2) ℂ (N.Fiber (p : S4))) =>
        fixedDeck f p (e 0) = eigFirst • e 0 ∧ fixedDeck f p (e 1) = eigOther • e 1
      let Sector := fun j : Fin ν => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
      let one : Fin ν := ⟨1, by omega⟩
      ∀ (L : (j : Fin ν) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Sector j p)),
        let certificate := fun (f : Fundamental) (fP : Positive) (fM : Negative) =>
          ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (D f) ∧
          (D f)^[ν] = id ∧
          (∀ (σ : (p : S4) → N.Fiber p), SmoothFund σ →
            ∃ tR : (p : S4) → N.Fiber p, SmoothFund tR ∧
              (∀ p, tR (rotate p) = f p (σ p)) ∧
              ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
                A tR (rotate p) (mfderiv (𝓡 4) (𝓡 4) rotate p v) = f p (A σ p v)) ∧
          (∀ z, (TP fP)^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          (∀ z, (TM fM)^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          (TP fP)^[2 * ν] = id ∧ (TM fM)^[2 * ν] = id ∧
          determinantLeibniz ∧
          (∀ (p : S4) (v w : N.Fiber p), N.determinant (rotate p) ![f p v, f p w] =
            N.determinant p ![v,w]) ∧
          (∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)), isEigenBasis f p e) ∧
          (∀ (p : S4) (v : N.Fiber p), HEq (L one p v) (f p v))
        d = d' ∧ P = P' ∧ M = M' ∧ D d = D d' ∧ TP P = TP P' ∧ TM M = TM M' ∧
        (∀ n : ℕ, (D d)^[n] = (D d')^[n] ∧ (TP P)^[n] = (TP P')^[n] ∧ (TM M)^[n] = (TM M')^[n]) ∧
        (∀ p : AxisGeom, fixedDeck d p = fixedDeck d' p) ∧
        (∀ p : S4, HEq (d' p) (lift gen p)) ∧
        (∀ p : AxisGeom, HEq (fixedDeck d' p) (lift gen (p : S4))) ∧
        (∀ (p : AxisGeom) (e : Basis (Fin 2) ℂ (N.Fiber (p : S4))), isEigenBasis d p e → isEigenBasis d' p e) ∧
        (certificate d P M → certificate d' P' M')

private theorem cast_read_heq (N : ASDSectors.NativeSU2Bundle.{0} S4)
    {p q r : S4} (h : q = r)
    (f : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber r) (g : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q)
    (hRead : ∀ x, f x = cast (congrArg N.Fiber h) (g x)) : HEq f g := by
  subst r
  exact heq_of_eq (LinearIsometryEquiv.ext hRead)

theorem the_original_selected_sphere_keeps_its_actual_three_generator_witnesses :
    ExpectedWholeB2533 := by
  delta ExpectedWholeB2533
  intro ν ell hNeZero hPos hLess N A θ deckAngle move gen rotate F Fundamental Positive Negative
    lift hGen hGen' d d' P P' M M' castRead plusRead minusRead
    hdRead hd'Read hPRead hP'Read hMRead hM'Read
    D TP TM SmoothFund determinantLeibniz AxisGeom fixedDeck eigFirst eigOther isEigenBasis
    Sector one L certificate
  have hd : d = d' := by
    funext p
    exact LinearIsometryEquiv.ext fun x => (hdRead p x).trans (hd'Read p x).symm
  have hP : P = P' := by
    funext p
    have hLinear : (P p).toLinearEquiv.toLinearMap = (P' p).toLinearEquiv.toLinearMap := by
      apply TensorProduct.ext'
      intro z x
      change P p (z ⊗ₜ[ℂ] x) = P' p (z ⊗ₜ[ℂ] x)
      rw [hPRead p z x, hP'Read p z x, hd]
    exact LinearIsometryEquiv.ext fun z => DFunLike.congr_fun hLinear z
  have hM : M = M' := by
    funext p
    have hLinear : (M p).toLinearEquiv.toLinearMap = (M' p).toLinearEquiv.toLinearMap := by
      apply TensorProduct.ext'
      intro z x
      change M p (z ⊗ₜ[ℂ] x) = M' p (z ⊗ₜ[ℂ] x)
      rw [hMRead p z x, hM'Read p z x, hd]
    exact LinearIsometryEquiv.ext fun z => DFunLike.congr_fun hLinear z
  have hD := congrArg D hd
  have hTP := congrArg TP hP
  have hTM := congrArg TM hM
  have hSource (p : S4) : HEq (d' p) (lift gen p) :=
    cast_read_heq N (congrFun hGen' p) (d' p) (lift gen p) (hd'Read p)
  refine ⟨hd, hP, hM, hD, hTP, hTM, ?_, ?_, hSource, ?_, ?_, ?_⟩
  · intro n
    exact ⟨congrArg (fun f => f^[n]) hD, congrArg (fun f => f^[n]) hTP,
      congrArg (fun f => f^[n]) hTM⟩
  · intro p
    exact congrArg (fun f => fixedDeck f p) hd
  · intro p
    exact (cast_heq _ _).trans (hSource (p : S4))
  · intro p e hBasis
    rw [← hd]
    exact hBasis
  · intro hCertificate
    rw [← hd, ← hP, ← hM]
    exact hCertificate

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereKeepsItsActualThreeGeneratorWitnesses
