import KnotHolonomy.ProofExecution20261113.SameSelectedSphereSectorLiftSuppliesItsActualDeterminantAndAdaptedAxis
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereUsesItsSameActualKernelInTheOriginalPhysicalQuotientGap

noncomputable section
open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Manifold TensorProduct InnerProductSpace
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
set_option maxHeartbeats 17000000
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereDeckSuppliesItsActualPhysicalQuotientGap

universe v

set_option linter.unusedVariables false in
def ExpectedWholeB2532 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν),
  ∀ (Zr : VectorBundleCore ℝ S4 ASDSectors.SU2Model Bool)
    (Zc : VectorBundleCore ℂ S4 ASDSectors.SU2Model Bool)
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Δ : ASDSectors.SU2Model [⋀^Fin 2]→L[ℂ] ℂ),
    (hCore : Zr.toFiberBundleCore = Zc.toFiberBundleCore) →
    (hFiber : N.Fiber = Zr.Fiber) →
    (hTopology : HEq N.totalTopology Zr.toTopologicalSpace) →
    (hBundle : HEq N.fiberBundle Zr.fiberBundle) →
    (hComplex : HEq N.complexVectorBundle Zc.vectorBundle) →
    (hNorm : ∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
    (hInner : ∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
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
        let totalLift := fun (g : DeckGroup ν) (q : Bundle.TotalSpace F N.Fiber) =>
          Bundle.TotalSpace.mk' F (move g q.proj) (lift g q.proj q.snd)
        (∀ (g h : DeckGroup ν) (q : Bundle.TotalSpace F N.Fiber),
          totalLift (h * g) q = totalLift h (totalLift g q)) →
        (∀ (g : DeckGroup ν) (p : S4) (x y : N.Fiber p),
          N.determinant (move g p) ![lift g p x, lift g p y] = N.determinant p ![x,y]) →
        SameSelectedTwistedSpinGeneratorResults N ν move lift →
        ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
          (hC : ∀ (f : S4 → ℂ) (σ : (p : S4) → N.Fiber p),
            ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → SmoothFund σ →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p)
          (hMetric : ∀ (s t : (p : S4) → N.Fiber p), SmoothFund s → SmoothFund t →
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
                inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
          (hASD : ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
            S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0)
          (hUnitary : ∀ i j p (x y : ASDSectors.SU2Model),
            inner ℂ (Zc.coordChange i j p x) (Zc.coordChange i j p y) = inner ℂ x y),
        ∃ (d : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p))
          (P : (p : S4) → TwistedPlus N p ≃ₗᵢ[ℂ] TwistedPlus N (rotate p))
          (M : (p : S4) → TwistedMinus N p ≃ₗᵢ[ℂ] TwistedMinus N (rotate p)),
          let D := fun q : Bundle.TotalSpace F N.Fiber =>
            Bundle.TotalSpace.mk' F (rotate q.proj) (d q.proj q.snd)
          let TP := fun z : Bundle.TotalSpace TensorModel (TwistedPlus N) =>
            Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (P z.proj z.snd)
          let TM := fun z : Bundle.TotalSpace TensorModel (TwistedMinus N) =>
            Bundle.TotalSpace.mk' TensorModel (rotate z.proj) (M z.proj z.snd)
          ∃ (hd : ∀ (p : S4) (x : N.Fiber p), d p x =
                cast (congrArg N.Fiber (congrFun hGen p)) (lift gen p x))
            (hTotal : ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ D)
            (hPower : D^[ν] = id)
            (hCovariance : ∀ (σ : (p : S4) → N.Fiber p), SmoothFund σ →
              ∃ tR : (p : S4) → N.Fiber p, SmoothFund tR ∧
                (∀ p, tR (rotate p) = d p (σ p)) ∧
                ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
                  A tR (rotate p) (mfderiv (𝓡 4) (𝓡 4) rotate p v) = d p (A σ p v))
            (hPurePlus : ∀ (p : S4) (z : NativePlus p) (x : N.Fiber p),
              P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x)
            (hPureMinus : ∀ (p : S4) (z : NativeMinus p) (x : N.Fiber p),
              M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x)
            (hHalfPlus : ∀ z, TP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd))
            (hHalfMinus : ∀ z, TM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd))
            (hFullPlus : TP^[2 * ν] = id)
            (hFullMinus : TM^[2 * ν] = id)
            (hSame : ∀ p, HEq (d p) (lift gen p))
            (hDetLeibniz : determinantLeibniz)
            (hTangent : ∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ))
            (hDet : ∀ a : S4,
              let chart := S4LocalTwistedCharts.fundamentalChart N a
              ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
                N.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
                  v 0 * w 1 - v 1 * w 0),
            let AxisGeom := ↥RoundS4CyclicGeometry.axis
            let fixedDeck : (p : AxisGeom) → N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber (p : S4) :=
              fun p => Eq.mp
                (congrArg (fun y : S4 => N.Fiber (p : S4) ≃ₗᵢ[ℂ] N.Fiber y)
                  (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
                (d (p : S4))
            let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
            let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
            ∃ (hEigen : ∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
              fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1),
              let Sector := fun j : Fin ν => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
              let one : Fin ν := ⟨1, by omega⟩
              let next := fun j : Fin ν => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν)
              ∃ (L : (j : Fin ν) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Sector j p))
                (hLTarget : ∀ j p, move (Multiplicative.ofAdd (j.val : ZMod ν)) p = Sector j p)
                (hLActual : ∀ j p, HEq (L j p) (lift (Multiplicative.ofAdd (j.val : ZMod ν)) p))
                (hLDet : ∀ j p (v w : N.Fiber p), N.determinant (Sector j p) ![L j p v, L j p w] =
                  N.determinant p ![v,w])
                (hLSmooth : ∀ j (s : (p : S4) → N.Fiber p), SmoothFund s →
                  ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
                    ∀ p, t (Sector j p) = L j p (s p))
                (hLOne : ∀ p (v : N.Fiber p), HEq (L one p v) (d p v))
                (hLStep : ∀ j p (v : N.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v))
                (hLiftDet : ∀ p (v w : N.Fiber p),
                  N.determinant (rotate p) ![d p v, d p w] = N.determinant p ![v,w])
                (hUnique : ∀ (d' : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p)),
                  (∀ p, HEq (d' p) (lift gen p)) → d' = d)
                (hAdapted : ∀ p : AxisGeom, ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
                  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
                  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
                  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
                  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5)),
                type_of% (@OriginalNativeSphereUsesItsSameActualKernelInTheOriginalPhysicalQuotientGap.the_same_native_sphere_uses_its_actual_kernel_in_the_original_physical_quotient_gap.{v}
                  N A hA hC hMetric hASD ν (lt_trans hPos hLess) d P M hTotal hCovariance
                  hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
                  ell hPos hLess hEigen hDet hDetLeibniz hTangent hLiftDet hAdapted
                  L hLDet hLSmooth hLOne hLStep Zr Zc hCore hFiber hTopology hBundle hComplex hNorm hInner
                  hUnitary)

/-- The selected sphere's actual generator and sector lifts give its full physical
quotient energy gap for the same kernel that supplies the original charge. -/
theorem the_same_selected_sphere_deck_supplies_its_actual_physical_quotient_gap :
    ExpectedWholeB2532.{v} := by
  delta ExpectedWholeB2532
  intro ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
    hNorm hInner hDetEq hDetModel hTransition θ deckAngle move gen read lift hStable hRead
    rotate A F determinantLeibniz hDetLeibniz hGen SmoothFund hTransport totalLift hCompose
    hLiftDetAll hSelected hA hC hMetric hASD hUnitary
  have hSectorPacket :=
    @SameSelectedSphereSectorLiftSuppliesItsActualDeterminantAndAdaptedAxis.the_same_selected_sphere_sector_lift_supplies_its_actual_determinant_and_adapted_axis
      ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
      hNorm hInner hDetEq hDetModel hTransition read lift hStable hRead
      A hDetLeibniz hGen hTransport hCompose hLiftDetAll hSelected
  obtain ⟨d, P, M, hd, hTotal, hPower, hCovariance, hPurePlus, hPureMinus, hHalfPlus, hHalfMinus,
    hFullPlus, hFullMinus, hSame, hLeibniz, hTangent, hDet, hEigen, hSectors⟩ := hSectorPacket
  obtain ⟨L, hLTarget, hLActual, hLDet, hLSmooth, hLOne, hLStep, hLiftDet, hUnique, hAdapted⟩ :=
    hSectors
  have hGap :=
    @OriginalNativeSphereUsesItsSameActualKernelInTheOriginalPhysicalQuotientGap.the_same_native_sphere_uses_its_actual_kernel_in_the_original_physical_quotient_gap.{v}
      N A hA hC hMetric hASD ν (lt_trans hPos hLess) d P M hTotal hCovariance
      hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
      ell hPos hLess hEigen hDet hLeibniz hTangent hLiftDet hAdapted
      L hLDet hLSmooth hLOne hLStep Zr Zc hCore hFiber hTopology hBundle hComplex hNorm hInner
      hUnitary
  exact ⟨d, P, M, hd, hTotal, hPower, hCovariance, hPurePlus, hPureMinus, hHalfPlus, hHalfMinus,
    hFullPlus, hFullMinus, hSame, hLeibniz, hTangent, hDet, hEigen,
    L, hLTarget, hLActual, hLDet, hLSmooth, hLOne, hLStep, hLiftDet, hUnique, hAdapted, hGap⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereDeckSuppliesItsActualPhysicalQuotientGap
