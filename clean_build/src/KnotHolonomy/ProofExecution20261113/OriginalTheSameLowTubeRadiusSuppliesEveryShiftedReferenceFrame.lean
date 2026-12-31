import KnotHolonomy.ProofExecution20261113.OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
import KnotHolonomy.ProofExecution20261113.OriginalTheRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell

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
open OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
open OriginalASDLinearizationToNativeFredholm
open CompletionOrientedNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLowTubeRadiusSuppliesEveryShiftedReferenceFrame

universe u

variable {K : Representative} {d : ImmersedDisk K}

private theorem equalRadialJets (G : Completion.Geometry d)
    (f g : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (h : f =ᶠ[𝓝 q] g) :
    mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
  rfl

-- The radial coordinate in the chosen integral may have been extended
-- outside the charts in an arbitrary way. Compare it on the open union
-- before taking derivatives, so the support and integral need no change.
private theorem physicalRadiusJets (G : Completion.Geometry d) :
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient d
  let X := ASDGeometry.Complement G
  let ι := fun q : X => q.val
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  range (Completion.surfaceMap d) ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
  ∀ R₀ : M → ℝ,
  (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) →
  let ρ := R₀ ∘ ι
  ∀ (t : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let q := normalChartPoint G (D' t) z hz hn
    let T := normalChartVector G (D' t) z hz hn
    let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
    let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
    ι q ∈ Ω ∧ ρ q = normalRadius z ∧ 0 < normalRadius z ∧
    (∀ v : Model 4, mvfderiv (𝓡 4) ρ q (T v) = fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ρ q (T u) = 1 ∧ mvfderiv (𝓡 4) ρ q (T w) = 0 ∧
    (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) ρ q (T v) = 0) ∧
    mvfderiv (𝓡 4) ρ q ≠ 0 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M X ι D' W s O Ω hsurf hsrc htest R₀ hread ρ
  obtain ⟨ho, R₁, _, _, _, _, hdirect, _, _, _, _, _, _, hchart⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc htest
  have heq (y : M) (hy : y ∈ Ω) : R₀ y = R₁ y := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    let z := (D' t).chart.symm y
    have hz : z ∈ (D' t).chart.source := (D' t).chart.map_target ht
    have he : (D' t).chart z = y := (D' t).chart.right_inv ht
    exact (congrArg R₀ he).symm.trans
      ((hread t z hz).trans ((hdirect t z hz).symm.trans (congrArg R₁ he)))
  have hi : Continuous ι := continuous_subtype_val
  intro t z hz hn q T u w
  obtain ⟨hq, _, hp, _, hd, hu, hw, hbase, hne, _⟩ := hchart t z hz hn
  have he : ρ =ᶠ[𝓝 q] R₁ ∘ ι := by
    filter_upwards [(ho.preimage hi).mem_nhds (show q ∈ ι ⁻¹' Ω from hq)] with p h
    exact heq (ι p) h
  refine ⟨hq, hread t z hz, hp, ?_⟩
  rw [equalRadialJets G ρ (R₁ ∘ ι) q he]
  exact ⟨hd, hu, hw, hbase, hne⟩

-- A nonzero radial vector with derivative one identifies the slope
-- uniquely. In particular, vanishing of the differential is equivalent
-- to vanishing of the one-dimensional derivative, including endpoints.
private theorem radialSlope (G : Completion.Geometry d)
    (ρ ψ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) (c : ℝ)
    (hv : mvfderiv (𝓡 4) ρ q v = 1)
    (hd : mvfderiv (𝓡 4) ψ q = c • mvfderiv (𝓡 4) ρ q) :
    (∀ w, mvfderiv (𝓡 4) ψ q w = c * mvfderiv (𝓡 4) ρ q w) ∧
    mvfderiv (𝓡 4) ψ q v = c ∧
    (mvfderiv (𝓡 4) ψ q = 0 ↔ c = 0) ∧
    ∀ a : ℝ, mvfderiv (𝓡 4) ψ q = a • mvfderiv (𝓡 4) ρ q ↔ a = c := by
  have happ (w : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) ψ q w = c * mvfderiv (𝓡 4) ρ q w := by
    rw [hd, _root_.smul_apply, smul_eq_mul]
  have hc : mvfderiv (𝓡 4) ψ q v = c := by
    rw [happ, hv, mul_one]
  refine ⟨happ, hc, ?_, ?_⟩
  · constructor
    · intro h
      rw [← hc, h, _root_.zero_apply]
    · intro h
      rw [hd, h, zero_smul]
  · intro a
    constructor
    · intro ha
      rw [ha, _root_.smul_apply, smul_eq_mul, hv, mul_one] at hc
      exact hc
    · intro ha
      rw [ha]
      exact hd

theorem theSameLowTubeRadiusSuppliesEveryShiftedReferenceFrame :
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
    ∀ (B : ASDConfiguration.SmoothSU2Connection E) (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    let M := Completion.Ambient d
    let X := ASDGeometry.Complement G
    let ι := fun q : X => q.val
    let H := actualCompletedHeight d
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let Ω := ⋃ t, (D' t).chart.target
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
    range (Completion.surfaceMap d) ⊆ Ω →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∀ (V : Set M) (a : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    let b := fun t y => a t y - omega • A t y
    let k := fun t x => normalCurvatureRead (a t) x - omega * normalCurvatureRead (A t) x
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (a t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (a t) x ∧
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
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
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
    ∀ (R₀ : M → ℝ) (r : ℝ) (ψ : X → ℝ) (ψ₀ : ℝ → ℝ),
    let ρ := R₀ ∘ ι
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) →
    (∀ q ∈ Shell ∩ Low, ι q ∈ V ∧
      mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) →
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      H (C.chart z) ≤ 1 → normalRadius z ≤ r →
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k t (baseCoordinates z)
    let r' := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r' ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r' • mvfderiv (𝓡 4) ρ q) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      H (C.chart z) ≤ 1 → normalRadius z ≤ r →
      let q := normalChartPoint G C z hz hn
      let T := normalChartVector G C z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      let c := deriv ψ₀ (normalRadius z)
      q ∈ Shell ∩ Low ∧ ι q ∈ V ∧ ρ q = normalRadius z ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) ψ q (T v) = c * radialCoefficient z v) ∧
      mvfderiv (𝓡 4) ψ q (T u) = c ∧ mvfderiv (𝓡 4) ψ q (T w) = 0 ∧
      (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) ψ q (T v) = 0) ∧
      (mvfderiv (𝓡 4) ψ q = 0 ↔ c = 0) ∧
      ∀ l : ℝ, mvfderiv (𝓡 4) ψ q = l • mvfderiv (𝓡 4) ρ q ↔ l = c) ∧
  ∀ (e : ℕ → Completion.Surface d) (D : ℕ → Set (Model 2)),
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ r}
  ∀ hU : ∀ n, U n ⊆ Z n,
  ∀ n z (h : z ∈ U n), H ((D' (e n)).chart z) ≤ 1 →
    let C := D' (e n)
    let hz := (hU n h).1
    let hn := (hU n h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k (e n) (baseCoordinates z)
    let r := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q := by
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
  intro hS B FA hFA M X ι H D' A Ω W s O hsurf hsrc htest V a b k hA hlocal
    R₀ r ψ ψ₀ ρ Shell Low hread hlow
  have hradius := physicalRadiusJets G D' W s O hsurf hsrc htest R₀ hread
  have hmem (t : Completion.Surface d) (z : Model 4) (hz : z ∈ (D' t).chart.source)
      (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (hh : H ((D' t).chart z) ≤ 1) (hr : normalRadius z ≤ r) :
      normalChartPoint G (D' t) z hz hn ∈ Shell ∩ Low := by
    obtain ⟨hΩ, hval, hp, _⟩ := hradius t z hz hn
    exact ⟨⟨hΩ, lt_of_lt_of_le hp hval.ge, hval.le.trans hr⟩, hh⟩
  have hframe :
      ∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      H (C.chart z) ≤ 1 → normalRadius z ≤ r →
      let q := normalChartPoint S.completion C z hz hn
      let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
      let F := k t (baseCoordinates z)
      let r' := normalRadius z
      ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
        (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
      normalCurvatureRead b' (baseCoordinates z) = F ∧
      H₀ ^ 2 = -1 ∧
      (∀ i j : Fin 4, i < j →
        ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
          (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
      (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
        S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
          ((b' (baseCoordinates z) (baseCoordinates (E i)) -
            omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
      ρ q = r' ∧
      (∀ v : Model 4,
        mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
          fderiv ℝ normalRadius z v ∧
        fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
      mvfderiv (𝓡 4) ψ q = deriv ψ₀ r' • mvfderiv (𝓡 4) ρ q := by
    intro t C z hz hn hh hr q E₄ w F r'
    obtain ⟨_, hval, _, hd, _⟩ := hradius t z hz hn
    obtain ⟨hv, hψ⟩ := hlow q (hmem t z hz hn hh hr)
    obtain ⟨ha, hcut, hR, hamb, hconn⟩ := hlocal t z hz hn hv
    obtain ⟨_, _, _, hk, _, H₀, hsq, hres, hall, _⟩ :=
      theShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame S hS FA hFA t (a t)
        z hz hn ha (hA t).contDiffAt hcut hR hamb
    refine ⟨b t, ρ, H₀, hk, hsq, ?_, hconn H₀ hres, hval, hd, ?_⟩
    · intro i j _hij
      exact hall i j
    · have hρ : ρ q = normalRadius z := hval
      rw [hρ] at hψ
      exact hψ
  refine ⟨hframe, ?_, ?_⟩
  · intro t C z hz hn hh hr q T u w c
    have hq := hmem t z hz hn hh hr
    obtain ⟨hv, hψ⟩ := hlow q hq
    obtain ⟨_, hval, _, hd, hu, hw, hbase, _⟩ := hradius t z hz hn
    have hρ : ρ q = normalRadius z := hval
    rw [hρ] at hψ
    obtain ⟨happ, hunit, hzero, hscalar⟩ := radialSlope G ρ ψ q (T u) c hu hψ
    refine ⟨hq, hv, hval, ?_, hunit, ?_, ?_, hzero, hscalar⟩
    · intro v
      exact (happ (T v)).trans (congrArg (fun y => c * y) ((hd v).1.trans (hd v).2))
    · exact (happ (T w)).trans ((congrArg (fun y => c * y) hw).trans (mul_zero c))
    · intro v h₂ h₃
      exact (happ (T v)).trans
        ((congrArg (fun y => c * y) (hbase v h₂ h₃)).trans (mul_zero c))
  · intro e D Z U hU n z h hh
    exact hframe (e n) z (hU n h).1 (hU n h).2 hh h.2.2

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
    ∀ (B : ASDConfiguration.SmoothSU2Connection E) (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    let M := Completion.Ambient d
    let X := ASDGeometry.Complement G
    let ι := fun q : X => q.val
    let H := actualCompletedHeight d
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let Ω := ⋃ t, (D' t).chart.target
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
    range (Completion.surfaceMap d) ⊆ Ω →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∀ (V : Set M) (a : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    let b := fun t y => a t y - omega • A t y
    let k := fun t x => normalCurvatureRead (a t) x - omega * normalCurvatureRead (A t) x
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (a t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (a t) x ∧
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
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
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
    ∀ (R₀ : M → ℝ) (r : ℝ) (ψ : X → ℝ) (ψ₀ : ℝ → ℝ),
    let ρ := R₀ ∘ ι
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) →
    (∀ q ∈ Shell ∩ Low, ι q ∈ V ∧
      mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) →
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      H (C.chart z) ≤ 1 → normalRadius z ≤ r →
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k t (baseCoordinates z)
    let r' := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r' ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r' • mvfderiv (𝓡 4) ρ q) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      H (C.chart z) ≤ 1 → normalRadius z ≤ r →
      let q := normalChartPoint G C z hz hn
      let T := normalChartVector G C z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      let c := deriv ψ₀ (normalRadius z)
      q ∈ Shell ∩ Low ∧ ι q ∈ V ∧ ρ q = normalRadius z ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) ψ q (T v) = c * radialCoefficient z v) ∧
      mvfderiv (𝓡 4) ψ q (T u) = c ∧ mvfderiv (𝓡 4) ψ q (T w) = 0 ∧
      (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) ψ q (T v) = 0) ∧
      (mvfderiv (𝓡 4) ψ q = 0 ↔ c = 0) ∧
      ∀ l : ℝ, mvfderiv (𝓡 4) ψ q = l • mvfderiv (𝓡 4) ρ q ↔ l = c) ∧
  ∀ (e : ℕ → Completion.Surface d) (D : ℕ → Set (Model 2)),
  let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
    ¬ (z 2 = 0 ∧ z 3 = 0)}
  let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
    0 < normalRadius z ∧ normalRadius z ≤ r}
  ∀ hU : ∀ n, U n ⊆ Z n,
  ∀ n z (h : z ∈ U n), H ((D' (e n)).chart z) ≤ 1 →
    let C := D' (e n)
    let hz := (hU n h).1
    let hn := (hU n h).2
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := k (e n) (baseCoordinates z)
    let r := normalRadius z
    ∃ (b' : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ASDGeometry.Complement G → ℝ)
      (H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q),
    normalCurvatureRead b' (baseCoordinates z) = F ∧
    H₀ ^ 2 = -1 ∧
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) ∧
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) ∧
    ρ q = r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ρ q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) ∧
    mvfderiv (𝓡 4) ψ q = deriv ψ₀ r • mvfderiv (𝓡 4) ρ q := theSameLowTubeRadiusSuppliesEveryShiftedReferenceFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLowTubeRadiusSuppliesEveryShiftedReferenceFrame
