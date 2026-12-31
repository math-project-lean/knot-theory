import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameActualTwistedSpinGeneratorWholeType

noncomputable section
open Set Function Manifold Bundle
open scoped Manifold ContDiff TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereGeneratorSuppliesItsActualDiracGeometricInput

open OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator
  (SameSelectedTwistedSpinGeneratorResults)

def ExpectedWholeB2432 : Prop :=
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  let S4 := RoundS4CyclicGeometry.S4
  let F := ASDSectors.SU2Model
  ∀ (N : ASDSectors.NativeSU2Bundle.{0} S4) (ν : ℕ),
    0 < ν →
    let G := Multiplicative (ZMod ν)
    let γ : G := Multiplicative.ofAdd (1 : ZMod ν)
    let θ : ℝ := 2 * Real.pi / (ν : ℝ)
    let R := RoundS4CyclicGeometry.sphereRotate θ
    ∀ (A : CovariantDerivative (𝓡 4) F N.Fiber)
      (move : G → S4 → S4) (lift : ∀ g p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move g p)),
      ∀ hGen : move γ = R,
        let SmoothFund := fun σ : (p : S4) → N.Fiber p =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' F p (σ p))
        (∀ (g : G) (σ : (p : S4) → N.Fiber p), SmoothFund σ →
          ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
            (∀ p, t (move g p) = lift g p (σ p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A t (move g p) (mfderiv (𝓡 4) (𝓡 4) (move g) p v) = lift g p (A σ p v)) →
        SameSelectedTwistedSpinGeneratorResults N ν move lift →
        ∃ (d : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (R p))
          (P : (p : S4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (R p))
          (M : (p : S4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (R p)),
          let D := fun q : Bundle.TotalSpace F N.Fiber =>
            Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)
          let TP := fun z : Bundle.TotalSpace TensorModel (TwistedPlus N) =>
            Bundle.TotalSpace.mk' TensorModel (R z.proj) (P z.proj z.snd)
          let TM := fun z : Bundle.TotalSpace TensorModel (TwistedMinus N) =>
            Bundle.TotalSpace.mk' TensorModel (R z.proj) (M z.proj z.snd)
          (∀ (p : S4) (x : N.Fiber p), d p x =
            cast (congrArg N.Fiber (congrFun hGen p)) (lift γ p x)) ∧
          ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ D ∧
          D^[ν] = id ∧
          (∀ (σ : (p : S4) → N.Fiber p), SmoothFund σ →
            ∃ tR : (p : S4) → N.Fiber p, SmoothFund tR ∧
              (∀ p, tR (R p) = d p (σ p)) ∧
              ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
                A tR (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = d p (A σ p v)) ∧
          (∀ (p : S4) (z : NativePlus p) (x : N.Fiber p),
            P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) ∧
          (∀ (p : S4) (z : NativeMinus p) (x : N.Fiber p),
            M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) ∧
          (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) ∧
          TP^[2 * ν] = id ∧ TM^[2 * ν] = id

private abbrev Sphere4 := RoundS4CyclicGeometry.S4

private theorem transport_native_connection_along_generator
    {N : ASDSectors.NativeSU2Bundle.{0} Sphere4}
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber)
    {base R : Sphere4 → Sphere4} (hGen : base = R)
    (lift : (p : Sphere4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (base p))
    (d : (p : Sphere4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (R p))
    (hd : ∀ (p : Sphere4) (x : N.Fiber p), d p x =
      cast (congrArg N.Fiber (congrFun hGen p)) (lift p x))
    (σ t : (p : Sphere4) → N.Fiber p)
    (ht : ∀ p, t (base p) = lift p (σ p))
    (hAt : ∀ (p : Sphere4) (v : TangentSpace (𝓡 4) p),
      A t (base p) (mfderiv (𝓡 4) (𝓡 4) base p v) = lift p (A σ p v)) :
    (∀ p, t (R p) = d p (σ p)) ∧
      ∀ (p : Sphere4) (v : TangentSpace (𝓡 4) p),
        A t (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = d p (A σ p v) := by
  subst R
  have hApply (p : Sphere4) (x : N.Fiber p) : d p x = lift p x := hd p x
  exact ⟨fun p => (ht p).trans (hApply p (σ p)).symm,
    fun p v => (hAt p v).trans (hApply p (A σ p v)).symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem the_original_selected_sphere_generator_supplies_its_actual_dirac_geometric_input :
    ExpectedWholeB2432 := by
  intro N ν hν G γ θ R A move lift hGen SmoothFund hTransport hSelected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d, hd, _, _, hPower, hSmooth, _, P, M,
    hPlus, hMinus, hPlusPowers, hMinusPowers⟩ := hSelected
  obtain ⟨hPlusPower, hPlusOrder⟩ := hPlusPowers
  obtain ⟨hMinusPower, hMinusOrder⟩ := hMinusPowers
  have hdR (p : Sphere4) (x : N.Fiber p) :
      d p x = cast (congrArg N.Fiber (congrFun hGen p)) (lift γ p x) := hd p x
  refine ⟨d, P, M, hdR, hSmooth, hPower, ?_, hPlus, hMinus,
    hPlusPower, hMinusPower, hPlusOrder, hMinusOrder⟩
  intro σ hσ
  obtain ⟨tR, htSmooth, ht, hAt⟩ := hTransport γ σ hσ
  exact ⟨tR, htSmooth,
    transport_native_connection_along_generator (N := N) A hGen (lift γ) d hdR σ tR ht hAt⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereGeneratorSuppliesItsActualDiracGeometricInput
