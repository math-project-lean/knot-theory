import KnotHolonomy.ProofExecution20261113.OriginalOneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart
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
set_option maxHeartbeats 65000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open OriginalOneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart
open OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion

universe u

/-- A shell of width r is allowed to touch its outer level. Insert
one intermediate width before taking the closure in the complement,
then take the relative closure in the original ambient open set. -/
private theorem liftShellClosure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : Y → X) (hi : Continuous ι)
    (V U : Set X) (O : ℝ → Set X) (L : Set Y) (r ε : ℝ)
    (hr : 0 < r) (he : r < ε)
    (ht : ∀ a : ℝ, 0 < a → a < ε → closure (V ∩ O a) ∩ V ⊆ U)
    (hl : ∀ p ∈ L, ι p ∈ V ∧ ∀ b : ℝ, r < b → ι p ∈ O b) :
    ∀ q ∈ closure L, ι q ∈ V → ι q ∈ U := by
  obtain ⟨a, hra, hae⟩ := exists_between he
  have hsub : L ⊆ ι ⁻¹' closure (V ∩ O a) := by
    intro p hp
    have h := hl p hp
    exact subset_closure (show ι p ∈ V ∩ O a from ⟨h.1, h.2 a hra⟩)
  have hclosed : IsClosed (ι ⁻¹' closure (V ∩ O a)) := isClosed_closure.preimage hi
  have hcl := closure_minimal hsub hclosed
  intro q hq hv
  exact ht a (hr.trans hra) hae ⟨hcl hq, hv⟩

/-- Fix the reference representative and the radius before accepting
the ambient component data. On each selected chart the same point
and frame now read both the normal derivative and the residue.
The conclusion about the plane also holds on the relative closure
of the derivative region of every smaller radial profile. -/
theorem theReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let D := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        let q := normalChartPoint G C z hz hn
          ∃ (hR : q.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' → plane q) ∧
    (∀ q : P, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ a : ℝ, 0 < a → a < ε →
      ∀ q : P, ι q ∈ closure (V ∩ O a) ∩ V → plane q) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          plane q ∧ ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      let L := {p : P | ι p ∈ V ∧ mvfderiv (𝓡 4) (χ ∘ R) p ≠ 0}
      ∀ q ∈ closure L, ι q ∈ V →
        ι q ∈ V' ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧
        (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      (D' t).chart z ∈ V → normalRadius z < ε →
      ι q ∈ V' ∧ plane q ∧ R q = normalRadius z ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = radialCoefficient z v) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius z) * radialCoefficient z v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius z) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius z) = 0)) ∧
    ∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w₀ : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w₀) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 ∧
        let C := D' t
          ∃ (hR : p.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber p.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) p.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections t)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane p ∧
          ∃ H₀ : E.Fiber p →L[ℂ] E.Fiber p,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber p, H₀ e = ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0) := by
  classical
  intro K disk ν omega S G E D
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
  intro hS M P ι sigmaSet D' W s O Ω hs hsurf hsrc htest
  obtain ⟨ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb, hdiff, hpos,
      hlim, hregion⟩ :=
    oneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart S W s O hs hsurf hsrc htest
  obtain ⟨FA, hFA, hUnique, hSingle, hCover⟩ :=
    adapted_residue_components_give_the_actual_single_curvature_plane S hS
  let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
    ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
  let R := R₀ ∘ ι
  refine ⟨FA, hFA, hUnique, ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb,
    hdiff, hpos, hlim, ?_⟩
  intro V hv hzV hvΩ ε hε hcut V' hdata
  obtain ⟨hu, hzu, huv, huΩ, heq, htubes, hinner, hplateau, hband,
      hshell, hdirections, hinverse⟩ :=
    hregion V hv hzV hvΩ ε hε hcut
  have hplane : ∀ q : P, ι q ∈ V' → plane q := by
    refine hCover (ι ⁻¹' V') ?_
    intro q hq
    obtain ⟨t, z, hz, hn, hpq, _, hV, _, _, _, _, _, _, _, _, _, hne, _⟩ :=
      hinverse q hq
    have hsupply := hdata t z hz hn hV
    exact ⟨t, z, hz, hn, hpq.symm, hne, hsupply⟩
  have hnear (q : P) (hq : ι q ∈ V') : ∀ᶠ p in 𝓝 q, plane p := by
    have hop : IsOpen (ι ⁻¹' V') := hu.preimage continuous_subtype_val
    have hq' : q ∈ ι ⁻¹' V' := hq
    filter_upwards [hop.mem_nhds hq'] with p hp
    exact hplane p hp
  have hcl (a : ℝ) (ha : 0 < a) (haε : a < ε) :
      closure (V ∩ O a) ∩ V ⊆ V' :=
    (htubes a ha haε).2.2.2
  refine ⟨hu, hzu, huv, huΩ, heq, htubes, hinner, hplateau, hband, hplane, hnear,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha hae q hq
    exact hplane q (hcl a ha hae hq)
  · intro r hr hre χ hχ hlo hhi q hq
    obtain ⟨htestχ, hloc⟩ := hshell r hr hre χ hχ hlo hhi q hq
    refine ⟨htestχ, ?_⟩
    intro hd
    have h := hloc hd
    exact ⟨hplane q h.1, h⟩
  · intro r hr hre χ hχ hlo hhi L q hq hvq
    have hL : ∀ p ∈ L, ι p ∈ V ∧ ∀ b : ℝ, r < b → ι p ∈ O b := by
      intro p hp
      change ι p ∈ V ∧ mvfderiv (𝓡 4) (χ ∘ R) p ≠ 0 at hp
      obtain ⟨hpv, hpd⟩ := hp
      have h := (hshell r hr hre χ hχ hlo hhi p hpv).2 hpd
      exact ⟨hpv, h.2.2.2.1⟩
    have huq := liftShellClosure ι continuous_subtype_val V V' O L r ε hr hre hcl hL q hq hvq
    have hcutq : (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1 :=
      (hband q huq).2.2.2.2.2
    exact ⟨huq, hplane q huq, hnear q huq, hcutq⟩
  · intro t z hz hn q T u w hV hl
    obtain ⟨hqΩ, hr, _, _, hvec, _, _, _, _, hchain⟩ := hdirections t z hz hn
    have hrq : R q = normalRadius z := hr
    have hlt : R q < ε := lt_of_eq_of_lt hrq hl
    have hq : ι q ∈ V' := ⟨⟨hV, hqΩ⟩, hlt⟩
    have hne : ∀ᶠ x in 𝓝 (R q), S.cutoff x = 1 := (hband q hq).2.2.1
    rw [hrq] at hne
    refine ⟨hq, hplane q hq, hrq, hne, ?_, hchain⟩
    intro v
    exact (hvec v).1.trans (hvec v).2
  · intro q hq
    obtain ⟨t, z, hz, hn, hpq, hqV, hV, ht, hinv, hW, hp, hs₂, he,
        hr, hO, hevent, hne, hder, hreg, hrad, hunit, hrot, htan, hnonzero⟩ :=
      hinverse q hq
    obtain ⟨hR, K₀, hAmb⟩ := hdata t z hz hn hV
    have hframe := hSingle t z hz hn hne hR K₀ hAmb
    exact ⟨t, z, hz, hn, hpq, hqV, hV, ht, hinv, hW, hp, hs₂, he,
      hr, hO, hevent, hne, hder, hreg, hrad, hunit, hrot, htan, hnonzero,
      hR, K₀, hAmb, hframe⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let D := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    (∀ t : Completion.Surface disk,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        let q := normalChartPoint G C z hz hn
          ∃ (hR : q.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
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
                  ASDReference.residueAction E D ⟨q.val,hR⟩ e)) →
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' → plane q) ∧
    (∀ q : P, ι q ∈ V' → ∀ᶠ p in 𝓝 q, plane p) ∧
    (∀ a : ℝ, 0 < a → a < ε →
      ∀ q : P, ι q ∈ closure (V ∩ O a) ∩ V → plane q) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          plane q ∧ ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      let L := {p : P | ι p ∈ V ∧ mvfderiv (𝓡 4) (χ ∘ R) p ≠ 0}
      ∀ q ∈ closure L, ι q ∈ V →
        ι q ∈ V' ∧ plane q ∧ (∀ᶠ p in 𝓝 q, plane p) ∧
        (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      let q := normalChartPoint G (D' t) z hz hn
      let T := normalChartVector G (D' t) z hz hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
      (D' t).chart z ∈ V → normalRadius z < ε →
      ι q ∈ V' ∧ plane q ∧ R q = normalRadius z ∧
      (∀ᶠ x in 𝓝 (normalRadius z), S.cutoff x = 1) ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = radialCoefficient z v) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius z) * radialCoefficient z v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius z) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius z) = 0)) ∧
    ∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w₀ : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w₀) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 ∧
        let C := D' t
          ∃ (hR : p.val ∈ D.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber p.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) p.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections t)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane p ∧
          ∃ H₀ : E.Fiber p →L[ℂ] E.Fiber p,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber p, H₀ e = ASDReference.residueAction E D ⟨p.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA p ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0) := theReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReferenceCurvatureHasOnePlaneOnTheSelectedRadialRegion
