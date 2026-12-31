import KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs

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

namespace KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorSuppliesItsActualSectorPowers

set_option linter.unusedVariables false in
def ExpectedWholeB2513 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν),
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
        let totalLift := fun (g : DeckGroup ν) (q : Bundle.TotalSpace F N.Fiber) =>
          Bundle.TotalSpace.mk' F (move g q.proj) (lift g q.proj q.snd)
        (∀ (g h : DeckGroup ν) (q : Bundle.TotalSpace F N.Fiber),
          totalLift (h * g) q = totalLift h (totalLift g q)) →
        (∀ (g : DeckGroup ν) (p : S4) (x y : N.Fiber p),
          N.determinant (move g p) ![lift g p x, lift g p y] = N.determinant p ![x,y]) →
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
      (∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (N.Fiber (p : S4)),
        fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1) ∧
      let Sector := fun j : Fin ν => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ)
      let one : Fin ν := ⟨1, by omega⟩
      let next := fun j : Fin ν => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν)
      ∃ L : (j : Fin ν) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (Sector j p),
        (∀ j p, move (Multiplicative.ofAdd (j.val : ZMod ν)) p = Sector j p) ∧
        (∀ j p, HEq (L j p) (lift (Multiplicative.ofAdd (j.val : ZMod ν)) p)) ∧
        (∀ j p (v w : N.Fiber p), N.determinant (Sector j p) ![L j p v, L j p w] = N.determinant p ![v,w]) ∧
        (∀ j (s : (p : S4) → N.Fiber p), SmoothFund s →
          ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧
            ∀ p, t (Sector j p) = L j p (s p)) ∧
        (∀ p (v : N.Fiber p), HEq (L one p v) (d p v)) ∧
        (∀ j p (v : N.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v))

private def transportFiberLift {N : ASDSectors.NativeSU2Bundle.{0} S4} {p q r : S4}
    (h : q = r) (e : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q) :
    N.Fiber p ≃ₗᵢ[ℂ] N.Fiber r :=
  cast (congrArg (fun x : S4 => N.Fiber p ≃ₗᵢ[ℂ] N.Fiber x) h) e

private theorem transported_fiber_lift_reads {N : ASDSectors.NativeSU2Bundle.{0} S4}
    {p q r : S4} (h : q = r) (e : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q) :
    let er := transportFiberLift (N := N) h e
    (∀ v,
      Bundle.TotalSpace.mk' ASDSectors.SU2Model r (er v) =
        Bundle.TotalSpace.mk' ASDSectors.SU2Model q (e v)) ∧
    (∀ v w, N.determinant r ![er v, er w] = N.determinant q ![e v, e w]) ∧
    ∀ (s : (x : S4) → N.Fiber x) v, s r = er v ↔ s q = e v := by
  cases h
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

private theorem fiber_lift_apply_heq {N : ASDSectors.NativeSU2Bundle.{0} S4} {p q r : S4}
    (h : q = r) {a : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q} {b : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber r}
    (hab : HEq a b) (v : N.Fiber p) : HEq (a v) (b v) := by
  cases h
  exact heq_of_eq (congrArg (fun e : N.Fiber p ≃ₗᵢ[ℂ] N.Fiber q => e v) (eq_of_heq hab))

private theorem dependent_read_heq {G : Type} {Y : G → Type}
    (f : (g : G) → Y g) {g h : G} (e : g = h) :
    HEq (f g) (f h) := by
  cases e
  rfl

private theorem total_fiber_heq {N : ASDSectors.NativeSU2Bundle.{0} S4}
    {q r : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber} (h : q = r) :
    HEq q.snd r.snd := by
  cases h
  rfl

private theorem actual_lifts_on_sector_targets {I G : Type} [Mul G]
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (move : G → S4 → S4) (lift : ∀ g p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move g p))
    (smooth : ((p : S4) → N.Fiber p) → Prop)
    (hSections : ∀ (g : G) (s : (p : S4) → N.Fiber p), smooth s →
      ∃ t : (p : S4) → N.Fiber p, smooth t ∧ ∀ p, t (move g p) = lift g p (s p))
    (hDet : ∀ g p (v w : N.Fiber p),
      N.determinant (move g p) ![lift g p v, lift g p w] = N.determinant p ![v,w])
    (idx : I → G) (sector : I → S4 → S4) (first : I) (next : I → I)
    (gen : G) (rotate : S4 → S4) (d : ∀ p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (rotate p))
    (hFirst : idx first = gen) (hNext : ∀ j, idx (next j) = gen * idx j)
    (hGen : move gen = rotate) (hd : ∀ p, HEq (d p) (lift gen p))
    (hSector : ∀ j p, move (idx j) p = sector j p)
    (hCompose :
      let total := fun (g : G) (q : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber) =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model (move g q.proj) (lift g q.proj q.snd)
      ∀ h g q, total (h * g) q = total h (total g q)) :
    ∃ L : (j : I) → (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (sector j p),
      (∀ j p, move (idx j) p = sector j p) ∧
      (∀ j p, HEq (L j p) (lift (idx j) p)) ∧
      (∀ j p (v w : N.Fiber p),
        N.determinant (sector j p) ![L j p v, L j p w] = N.determinant p ![v,w]) ∧
      (∀ j (s : (p : S4) → N.Fiber p), smooth s →
        ∃ t : (p : S4) → N.Fiber p, smooth t ∧ ∀ p, t (sector j p) = L j p (s p)) ∧
      (∀ p (v : N.Fiber p), HEq (L first p v) (d p v)) ∧
      (∀ j p (v : N.Fiber p),
        HEq (L first (sector j p) (L j p v)) (L (next j) p v)) := by
  let L (j : I) (p : S4) := transportFiberLift (N := N) (hSector j p) (lift (idx j) p)
  have hLift (j : I) (p : S4) : HEq (L j p) (lift (idx j) p) := cast_heq _ _
  refine ⟨L, hSector, hLift, ?_, ?_, ?_, ?_⟩
  · intro j p v w
    exact ((transported_fiber_lift_reads (N := N) (hSector j p) (lift (idx j) p)).2.1 v w).trans
      (hDet (idx j) p v w)
  · intro j s hs
    obtain ⟨t, ht, hValues⟩ := hSections (idx j) s hs
    refine ⟨t, ht, fun p => ?_⟩
    exact ((transported_fiber_lift_reads (N := N) (hSector j p) (lift (idx j) p)).2.2 t (s p)).mpr
      (hValues p)
  · intro p v
    have hTarget : sector first p = rotate p :=
      (hSector first p).symm.trans
        ((congrArg (fun g : G => move g p) hFirst).trans (congrFun hGen p))
    have hOriginal : HEq (L first p) (lift gen p) :=
      (hLift first p).trans (dependent_read_heq (fun g => lift g p) hFirst)
    exact fiber_lift_apply_heq (N := N) hTarget (hOriginal.trans (hd p).symm) v
  · intro j p v
    let q := Bundle.TotalSpace.mk' ASDSectors.SU2Model p v
    let total (g : G) (r : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber) :=
      Bundle.TotalSpace.mk' ASDSectors.SU2Model (move g r.proj) (lift g r.proj r.snd)
    let sectorTotal (i : I) (r : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber) :=
      Bundle.TotalSpace.mk' ASDSectors.SU2Model (sector i r.proj) (L i r.proj r.snd)
    have hTotal (i : I) (r : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber) :
        sectorTotal i r = total (idx i) r :=
      (transported_fiber_lift_reads (N := N) (hSector i r.proj) (lift (idx i) r.proj)).1 r.snd
    have hEquality : sectorTotal first (sectorTotal j q) = sectorTotal (next j) q := calc
      _ = total gen (total (idx j) q) := by rw [hTotal first, hTotal j, hFirst]
      _ = total (gen * idx j) q := (hCompose gen (idx j) q).symm
      _ = _ := by rw [hTotal (next j), hNext j]
    exact total_fiber_heq (N := N) hEquality

set_option maxHeartbeats 1800000 in
theorem the_same_selected_sphere_dirac_generator_supplies_its_actual_sector_powers :
    ExpectedWholeB2513 := by
  unfold ExpectedWholeB2513
  intro ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
    hNorm hInner hDetEq hDetModel hTransition θ deckAngle move gen read lift hStable hRead
    rotate A F determinantLeibniz hDetLeibniz hGen SmoothFund hTransport totalLift hCompose
    hLiftDet hSelected
  have hBase :=
    @_root_.KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorHasItsActualAxisSpectralInputs.the_same_selected_sphere_dirac_generator_has_its_actual_axis_spectral_inputs
      ν ell hNeZero hPos hLess Zr Zc N Δ hCore hFiber hTopology hBundle hComplex
      hNorm hInner hDetEq hDetModel hTransition read lift hStable hRead
      A hDetLeibniz hGen hTransport hSelected
  obtain ⟨d, P, M, hd, hSmooth, hPower, hConnection, hPlus, hMinus, hPlusPower, hMinusPower,
    hPlusOrder, hMinusOrder, hSame, hLeibniz, hTangent, hDet, hEigen⟩ := hBase
  refine ⟨d, P, M, hd, hSmooth, hPower, hConnection, hPlus, hMinus, hPlusPower, hMinusPower,
    hPlusOrder, hMinusOrder, hSame, hLeibniz, hTangent, hDet, hEigen, ?_⟩
  intro Sector one next
  let idx (j : Fin ν) : DeckGroup ν := Multiplicative.ofAdd (j.val : ZMod ν)
  have hFirst : idx one = gen := by
    change Multiplicative.ofAdd ((1 : ℕ) : ZMod ν) = Multiplicative.ofAdd (1 : ZMod ν)
    rw [Nat.cast_one]
  have hNext (j : Fin ν) : idx (next j) = gen * idx j := by
    change Multiplicative.ofAdd (((j.val + 1) % ν : ℕ) : ZMod ν) =
      Multiplicative.ofAdd ((1 : ZMod ν) + (j.val : ZMod ν))
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, add_comm]
  have hSector (j : Fin ν) : ∀ p, move (idx j) p = Sector j p := by
    have hAngle : deckAngle (idx j) = (j.val : ℝ) * θ := by
      change 2 * Real.pi * (((j.val : ZMod ν).val : ℕ) : ℝ) / (ν : ℝ) =
        (j.val : ℝ) * (2 * Real.pi / (ν : ℝ))
      rw [ZMod.val_natCast_of_lt j.isLt]
      ring
    exact fun p => congrArg (fun t : ℝ => RoundS4CyclicGeometry.sphereRotate t p) hAngle
  have hSections (g : DeckGroup ν) (s : (p : S4) → N.Fiber p) (hs : SmoothFund s) :
      ∃ t : (p : S4) → N.Fiber p, SmoothFund t ∧ ∀ p, t (move g p) = lift g p (s p) := by
    obtain ⟨t, ht, hValues, _⟩ := hTransport g s hs
    exact ⟨t, ht, hValues⟩
  exact actual_lifts_on_sector_targets N move lift SmoothFund hSections hLiftDet
    idx Sector one next gen rotate d hFirst hNext hGen hSame hSector
    (fun h g q => hCompose g h q)

end KnotHolonomy.ProofExecution20261113.SameSelectedSphereDiracGeneratorSuppliesItsActualSectorPowers
