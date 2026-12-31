import KnotHolonomy.ProofExecution20261113.OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open ASDGeometry
open OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane

namespace KnotHolonomy.ProofExecution20261113.OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame

universe u

private theorem shiftedBaseJet
    (a A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ) (x : Model 2)
    (ha : ContDiffAt ℝ ∞ a x) (hA : ContDiffAt ℝ ∞ A x) :
    let b := fun y => a y - omega • A y
    ContDiffAt ℝ ∞ b x ∧
    fderiv ℝ b x = fderiv ℝ a x - omega • fderiv ℝ A x ∧
    (∀ v w : Model 2, fderiv ℝ b x v w =
      fderiv ℝ a x v w - omega * fderiv ℝ A x v w) ∧
    normalCurvatureRead b x =
      normalCurvatureRead a x - omega * normalCurvatureRead A x := by
  intro b
  have ha' : DifferentiableAt ℝ a x := ha.differentiableAt (by simp)
  have hA' : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  have hd : fderiv ℝ b x = fderiv ℝ a x - omega • fderiv ℝ A x :=
    (ha'.hasFDerivAt.sub (hA'.hasFDerivAt.const_smul omega)).fderiv
  have hslots (v w : Model 2) : fderiv ℝ b x v w =
      fderiv ℝ a x v w - omega * fderiv ℝ A x v w := by
    rw [hd]
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  refine ⟨ha.sub ((contDiffAt_const (c := omega)).smul hA), hd, hslots, ?_⟩
  unfold normalCurvatureRead
  rw [hd]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

section Ordered

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

-- Both sides of the formula are alternating. In particular, no reversed
-- ambient derivative or second choice of the generator is needed.
private theorem allComponents
    {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (T : X [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (w : Fin 4 → X) (H : V →L[ℂ] V) (k : ℝ) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let c := fun i j : Fin 4 => k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd V (T ![w i,w j]) = c i j • H) →
    ∀ i j : Fin 4,
      ASDAdjoint.AdjointFiber.toEnd V (T ![w i,w j]) = c i j • H := by
  intro E₄ c h i j
  rcases lt_trichotomy i j with hij | he | hji
  · exact h i j hij
  · subst j
    have hzero : T ![w i,w i] = 0 :=
      T.map_eq_zero_of_eq ![w i,w i] (i := 0) (j := 1) rfl (by decide)
    have hdiag : c i i = 0 := by
      dsimp only [c]
      ring
    rw [hzero, hdiag, zero_smul]; rfl
  · have hswap : (![w j,w i] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![w i,w j] := by
      funext m
      fin_cases m <;> rfl
    have hneg : T ![w i,w j] = -T ![w j,w i] := by
      rw [← hswap]
      exact T.map_swap (v := ![w j,w i]) (i := 0) (j := 1) (by decide)
    have hc : c i j = -c j i := by
      dsimp only [c]
      ring
    rw [hneg, hc, neg_smul]
    have he : -(ASDAdjoint.AdjointFiber.toEnd V (T ![w j,w i])) = -(c j i • H) :=
      congrArg (fun A : V →L[ℂ] V => -A) (h j i hji)
    exact he

-- Contracting on the right by the very same residue recovers the
-- coefficient with a minus sign. This works for zero entries as well.
omit [FiniteDimensional ℂ V] in
private theorem residueContractions
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (c : Fin 4 → Fin 4 → ℝ)
    (hsq : H ^ 2 = -1)
    (h : ∀ i j, ASDAdjoint.AdjointFiber.toEnd V (T i j) = c i j • H) :
    let L := fun i j => ASDAdjoint.AdjointFiber.toEnd V (T i j)
    (∀ i j e, L i j (H e) = (-c i j) • e) ∧
    (∀ i j m n e, L i j (L m n e) = (-(c i j * c m n)) • e) ∧
    (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
    (∀ i j (e : V), e ≠ 0 → (T i j = 0 ↔ c i j = 0)) ∧
    ∀ i j (e : V), e ≠ 0 → ∀ d : ℝ, L i j (H e) = (-d) • e ↔ d = c i j := by
  intro L
  have hneg (e : V) : H (H e) = -e := by
    rw [pow_two] at hsq
    exact congrArg (fun A : V →L[ℂ] V => A e) hsq
  have hread (i j : Fin 4) (e : V) : L i j (H e) = (-c i j) • e := by
    change ASDAdjoint.AdjointFiber.toEnd V (T i j) (H e) = _
    rw [h i j]
    change c i j • H (H e) = _
    rw [hneg, smul_neg, neg_smul]
  have hproduct (i j m n : Fin 4) (e : V) :
      L i j (L m n e) = (-(c i j * c m n)) • e := by
    have hm : L m n e = c m n • H e :=
      congrArg (fun A : V →L[ℂ] V => A e) (h m n)
    have hlin : L i j (c m n • H e) = c m n • L i j (H e) :=
      map_smul ((L i j).restrictScalars ℝ) (c m n) (H e)
    rw [hm, hlin, hread, smul_smul, mul_neg, mul_comm (c m n)]
  have hrecover (i j : Fin 4) (e : V) (he : e ≠ 0) (d : ℝ) :
      L i j (H e) = (-d) • e ↔ d = c i j := by
    rw [hread]
    constructor
    · intro heq
      have hscalar : -c i j = -d := smul_left_injective ℝ he heq
      exact (neg_injective hscalar).symm
    · intro heq
      rw [heq]
  refine ⟨hread, hproduct, ?_, ?_, hrecover⟩
  · intro i j m n
    apply ContinuousLinearMap.ext
    intro e
    change L i j (L m n e) = L m n (L i j e)
    rw [hproduct, hproduct, mul_comm (c i j)]
  · intro i j e he
    constructor
    · intro hz
      apply Eq.symm
      apply (hrecover i j e he 0).mp
      change ASDAdjoint.AdjointFiber.toEnd V (T i j) (H e) = _
      rw [hz, neg_zero, zero_smul]; rfl
    · intro hc
      apply Subtype.ext
      have heq := h i j
      rw [hc, zero_smul] at heq
      exact heq

omit [FiniteDimensional ℂ V] in
private theorem matrixComponents
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (c : Fin 4 → Fin 4 → ℝ) (k : ℝ)
    (h : ∀ i j, ASDAdjoint.AdjointFiber.toEnd V (T i j) = c i j • H)
    (o : OrthonormalBasis (Fin 2) ℂ V) :
    let M := fun i j => LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd V (T i j)).toLinearMap
    let J := LinearMap.toMatrix o.toBasis o.toBasis H.toLinearMap
    ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0) →
    (∀ i j, k = 0 → c i j = 0) →
    (∀ i j, M i j = c i j • J) ∧
    (∀ i j a b, M i j a b = c i j • J a b) ∧
    ((∀ i j, M i j = 0) ↔ k = 0) ∧
    ((∀ i j, T i j = 0) ↔ k = 0) := by
  intro M J htest hc
  have hm (i j : Fin 4) : M i j = c i j • J := by
    dsimp only [M, J]
    rw [h i j]
    exact map_smul ((LinearMap.toMatrix o.toBasis o.toBasis).toLinearMap.restrictScalars ℝ)
      (c i j) H.toLinearMap
  have hzero : (∀ i j, M i j = 0) ↔ k = 0 := by
    constructor
    · intro hall
      exact htest.mp (fun i j _ => hall i j)
    · intro hk i j
      rw [hm, hc i j hk, zero_smul]
  refine ⟨hm, ?_, hzero, ?_⟩
  · intro i j a b
    exact congrArg (fun D : Matrix (Fin 2) (Fin 2) ℂ => D a b) (hm i j)
  · constructor
    · intro hall
      apply hzero.mp
      intro i j
      dsimp only [M]
      rw [hall i j]
      exact map_zero (LinearMap.toMatrix o.toBasis o.toBasis)
    · intro hk i j
      apply Subtype.ext
      have heq := h i j
      rw [hc i j hk, zero_smul] at heq
      exact heq

end Ordered

theorem theShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ FA : ASDClosedGraph.TwoForm E,
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    ∀ (t : Completion.Surface d) (a : Model 2 → Model 2 →L[ℝ] ℝ),
    let C := S.metricData.normalCharts t
    let A := S.metricData.normalConnections t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let x := baseCoordinates z
    let q := normalChartPoint G C z hz hn
    let K₀ := normalCurvatureRead a x
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ContDiffAt ℝ ∞ a x →
    ContDiffAt ℝ ∞ A x →
    (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) →
    ∀ hR : q.val ∈ R.neighborhood,
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
    let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
    let b' := fun y => a y - omega • A y
    let k := K₀ - omega * normalCurvatureRead A x
    let c := fun i j : Fin 4 => k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)
    let L := fun i j => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (FA q ![w i,w j])
    ContDiffAt ℝ ∞ b' x ∧
    fderiv ℝ b' x = fderiv ℝ a x - omega • fderiv ℝ A x ∧
    (∀ v u : Model 2, fderiv ℝ b' x v u =
      fderiv ℝ a x v u - omega * fderiv ℝ A x v u) ∧
    normalCurvatureRead b' x = k ∧
    LinearIndependent ℝ w ∧
    ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      H₀ ^ 2 = -1 ∧
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      (∀ i j, L i j = c i j • H₀) ∧
      (∀ i j, L i j =
        (normalCurvatureRead b' x * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
      L 0 1 = k • H₀ ∧
      (∀ i j e, L i j (H₀ e) = (-c i j) • e) ∧
      (∀ i j m n e, L i j (L m n e) = (-(c i j * c m n)) • e) ∧
      (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
      (∀ i j (e : E.Fiber q), e ≠ 0 → (FA q ![w i,w j] = 0 ↔ c i j = 0)) ∧
      (∀ i j (e : E.Fiber q), e ≠ 0 → ∀ d₀ : ℝ,
        L i j (H₀ e) = (-d₀) • e ↔ d₀ = c i j) ∧
      (∀ (hR' : q.val ∈ R.neighborhood) (H' : E.Fiber q →L[ℂ] E.Fiber q),
        (∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) →
        H' = H₀ ∧ H' ^ 2 = -1 ∧
        ∀ i j, L i j = c i j • H') ∧
      ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
        let M := fun i j => LinearMap.toMatrix o.toBasis o.toBasis (L i j).toLinearMap
        let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
        (∀ i j, M i j = c i j • J) ∧
        (∀ i j m n, M i j m n = c i j • J m n) ∧
        ((∀ i j, M i j = 0) ↔ k = 0) ∧
        ((∀ i j, FA q ![w i,w j] = 0) ↔ k = 0) := by
  intro K d ν omega S G E R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hS FA hFA t a C A z hz hn x q K₀ E₄ ha hA hcut hR hamb w b' k c L
  obtain ⟨hb, hd, hslot, hcurv⟩ := shiftedBaseJet a A omega x ha hA
  obtain ⟨F₀, _, huniq, hplanes, _⟩ :=
    adapted_residue_components_give_the_actual_single_curvature_plane S hS
  have heq : FA = F₀ := huniq FA hFA
  subst F₀
  obtain ⟨hli, _, H₀, hsq, hres, hupper, htrans, hbase, hmat⟩ :=
    hplanes t z hz hn hcut hR K₀ hamb
  have hall : ∀ i j, L i j = c i j • H₀ :=
    allComponents (FA q) w H₀ k hupper
  have hshift (i j : Fin 4) : L i j =
      (normalCurvatureRead b' x * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀ := by
    have hk : normalCurvatureRead b' x = k := hcurv
    rw [hk]
    exact hall i j
  obtain ⟨hread, hmul, hcomm, hzero, hrecovery⟩ :=
    residueContractions (fun i j => FA q ![w i,w j]) H₀ c hsq hall
  -- The comparison with the flat reference may supply a different
  -- membership proof at q. Its generator is forced by the fiber action
  -- even where the correcting scalar vanishes.
  have hcanonical (hR' : q.val ∈ R.neighborhood)
      (H' : E.Fiber q →L[ℂ] E.Fiber q)
      (h' : ∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) :
      H' = H₀ ∧ H' ^ 2 = -1 ∧ ∀ i j, L i j = c i j • H' := by
    have hu : H' = H₀ := by
      apply ContinuousLinearMap.ext
      intro e
      exact (h' e).trans (hres e).symm
    subst H'
    exact ⟨rfl, hsq, hall⟩
  refine ⟨hb, hd, hslot, hcurv, hli, H₀, hsq, hres, hall, hshift, htrans,
    hbase, hread, hmul, hcomm, hzero, hrecovery, hcanonical, ?_⟩
  intro o
  obtain ⟨_, _, _, _, htest⟩ := hmat o
  apply matrixComponents (fun i j => FA q ![w i,w j]) H₀ c k hall o htest
  intro i j hk
  dsimp only [c]
  rw [hk, zero_mul]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ FA : ASDClosedGraph.TwoForm E,
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    ∀ (t : Completion.Surface d) (a : Model 2 → Model 2 →L[ℝ] ℝ),
    let C := S.metricData.normalCharts t
    let A := S.metricData.normalConnections t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let x := baseCoordinates z
    let q := normalChartPoint G C z hz hn
    let K₀ := normalCurvatureRead a x
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ContDiffAt ℝ ∞ a x →
    ContDiffAt ℝ ∞ A x →
    (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) →
    ∀ hR : q.val ∈ R.neighborhood,
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
    let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
    let b' := fun y => a y - omega • A y
    let k := K₀ - omega * normalCurvatureRead A x
    let c := fun i j : Fin 4 => k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)
    let L := fun i j => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (FA q ![w i,w j])
    ContDiffAt ℝ ∞ b' x ∧
    fderiv ℝ b' x = fderiv ℝ a x - omega • fderiv ℝ A x ∧
    (∀ v u : Model 2, fderiv ℝ b' x v u =
      fderiv ℝ a x v u - omega * fderiv ℝ A x v u) ∧
    normalCurvatureRead b' x = k ∧
    LinearIndependent ℝ w ∧
    ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      H₀ ^ 2 = -1 ∧
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      (∀ i j, L i j = c i j • H₀) ∧
      (∀ i j, L i j =
        (normalCurvatureRead b' x * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
      L 0 1 = k • H₀ ∧
      (∀ i j e, L i j (H₀ e) = (-c i j) • e) ∧
      (∀ i j m n e, L i j (L m n e) = (-(c i j * c m n)) • e) ∧
      (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
      (∀ i j (e : E.Fiber q), e ≠ 0 → (FA q ![w i,w j] = 0 ↔ c i j = 0)) ∧
      (∀ i j (e : E.Fiber q), e ≠ 0 → ∀ d₀ : ℝ,
        L i j (H₀ e) = (-d₀) • e ↔ d₀ = c i j) ∧
      (∀ (hR' : q.val ∈ R.neighborhood) (H' : E.Fiber q →L[ℂ] E.Fiber q),
        (∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) →
        H' = H₀ ∧ H' ^ 2 = -1 ∧
        ∀ i j, L i j = c i j • H') ∧
      ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
        let M := fun i j => LinearMap.toMatrix o.toBasis o.toBasis (L i j).toLinearMap
        let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
        (∀ i j, M i j = c i j • J) ∧
        (∀ i j m n, M i j m n = c i j • J m n) ∧
        ((∀ i j, M i j = 0) ↔ k = 0) ∧
        ((∀ i j, FA q ![w i,w j] = 0) ↔ k = 0) := theShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame
