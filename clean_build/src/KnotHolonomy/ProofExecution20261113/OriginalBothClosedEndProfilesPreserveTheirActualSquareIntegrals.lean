import KnotHolonomy.ProofExecution20261113.OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral
import KnotHolonomy.ProofExecution20261113.OriginalClosedScalarGraphHasItsActualEndSquareIntegral

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (closedGraph)
open OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral
open OriginalClosedScalarGraphHasItsActualEndSquareIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals

universe u

section Representatives

variable {Y : Type*} [MeasurableSpace Y] {τ : Measure ℝ} {σ : Measure Y}

private abbrev Three := EuclideanSpace ℝ (Fin 3)

/-- Intersect the two full sets of times before intersecting the two
spatial full sets. The three differences all use the same matrix value. -/
private theorem actual_curl_rows
    (U : ℝ → Y → Three) (D : ℝ → Y → Fin 3 × Fin 3 → ℝ) (L : Fin 3 → ℝ → Y → ℝ)
    (hu : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, U t p i = L i t p)
    (hd : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ,
      D t p (1,2) - D t p (2,1) = L 0 t p ∧
      D t p (2,0) - D t p (0,2) = L 1 t p ∧
      D t p (0,1) - D t p (1,0) = L 2 t p) :
    ∀ᵐ t ∂τ, ∀ᵐ p ∂σ,
      D t p (1,2) - D t p (2,1) = U t p 0 ∧
      D t p (2,0) - D t p (0,2) = U t p 1 ∧
      D t p (0,1) - D t p (1,0) = U t p 2 := by
  filter_upwards [hu, hd] with t hut hdt
  filter_upwards [hut, hdt] with p hp hp'
  exact ⟨hp'.1.trans (hp 0).symm,
    hp'.2.1.trans (hp 1).symm, hp'.2.2.trans (hp 2).symm⟩

/-- Transfer the simultaneous scalar coordinates to the chosen product
representative. No assertion about evaluating an arbitrary L² class on
a prescribed product null set is needed. -/
private theorem representative_rows
    (A : ℝ × Y → Three) (U : ℝ → Y → Three)
    (B₀ : ℝ × Y → Three) (W : ℝ → Y → Three) (L : Fin 3 → ℝ → Y → ℝ)
    (hr : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, A (t,p) = U t p ∧ B₀ (t,p) = W t p)
    (hu : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, U t p i = L i t p) :
    ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, A (t,p) i = L i t p := by
  filter_upwards [hr, hu] with t hrt hut
  filter_upwards [hrt, hut] with p hrp hup
  intro i
  exact (congrArg (fun v : Three => v i) hrp.1).trans (hup i)

end Representatives

/-- The representatives are a dependent pair over each end base. Choose
the pair together, retaining the proof for that exact pair. -/
private theorem select_products {Y : Bool → Type*}
    {p : ∀ side, Y side → Y side → Prop}
    (hs : ∀ side, ∃ a b : Y side, p side a b) :
    ∃ A B : ∀ side, Y side, ∀ side, p side (A side) (B side) := by
  let A := fun side => Classical.choose (hs side)
  have hA (side : Bool) : ∃ b : Y side, p side (A side) b :=
    Classical.choose_spec (hs side)
  let B := fun side => Classical.choose (hA side)
  exact ⟨A, B, fun side => Classical.choose_spec (hA side)⟩

/-- Both closed graph profiles use one fixed cutoff. On each end the
doubled field and the cutoff pairing integrate to the energy of the same
global limit, restricted to the original native region. -/
theorem both_closed_end_profiles_preserve_their_actual_square_integrals :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν → ∀ hn : (ν : ℝ) ≠ 0,
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V := EuclideanSpace ℝ (Fin 3)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (b : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => b q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (b : ℕ → F),
    (∀ n q, ASDGeometry.hodgeAt G g q (b n q) = b n q) →
    (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (b n) q) →
    Tendsto Zn atTop (𝓝 Z) →
    ∀ (L : ∀ side, Fin 3 → Slice side) (Ln : ∀ side, ℕ → Fin 3 → Slice side),
    (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) →
    (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      Ln side n i t p = b n (endRead side (t,p))
        ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) →
    let X := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    ∀ a β : ∀ side, ℝ → X side,
    (∀ side, MemLp (a side) 2 timeVol) →
    (∀ side, MemLp (β side) 2 timeVol) →
    (∀ side t, β side t - β side 1 = ASDGeometry.endTimeSign side •
      ∫ r in Ioc 1 t, a side r ∂timeVol) →
    let U := fun side t => (WithLp.ofLp (a side t).val).1
    let W := fun side t => (WithLp.ofLp (β side t).val).1
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      ∀ i : Fin 3, U side t p i = L side i t p) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let D := (WithLp.ofLp (β side t).val).2 p
      D (1,2) - D (2,1) = L side 0 t p ∧
      D (2,0) - D (0,2) = L side 1 t p ∧
      D (0,1) - D (1,0) = L side 2 t p) →
    ∃ χ χ' : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
      ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
        let six : V → V → V₂ := fun u v =>
          WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
        let d := fun t => 1 - χ t
        let old := fun side x => six (A side x) (A side x)
        let η := fun side (x : ℝ × EndBase K side) =>
          six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
            (d x.1 • A side x)
        let Q := fun side x => inner ℝ (η side x) (J (η side x))
        ∀ side,
          let total := ∫ q in R side, ‖Z q‖ ^ 2 ∂μ
          ActualUncutEndRead S side (c side) ∧
          StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
          StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            A side (t,p) = U side t p ∧ B₀ side (t,p) = W side t p) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
          MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
          (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
          (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
          Integrable (Q side) (ρ side) ∧
          Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
          total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (R side)), Z q = 0) ↔ L side = 0) ∧
          (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
          (∫ x, Q side x ∂ρ side) = total ∧
          (∀ T ≥ (7 : ℝ) / 4,
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total) := by
  classical
  intro K disk ν omega S hG hν hn G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ timeVol spaceVol ρ Slice R c frame z endRead hc hPres hFrame V₂ V perm J F e readZero Z Zn b hSelf hZn hZ L Ln hL hLn X a β ha hβ hstep U W hU hD

  -- Only the three mixed scalar rows occur in this limit.
  have htotal (side : Bool) :=
    the_closed_scalar_graph_has_its_actual_end_square_integral S hG hν side
      (c side) (frame side) (hFrame side) (hPres side)
      Z Zn b hSelf hZn hZ (L side) (Ln side) (hL side) (hLn side)

  -- The choice of cut precedes both evaluations at the end knots.
  obtain ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, hcut⟩ :=
    closed_end_cut_preserves_its_physical_six_coordinate_integral
      (5 / 4) (7 / 4) (by norm_num) (by norm_num)
  have hrows (side : Bool) :=
    actual_curl_rows (τ := timeVol) (σ := spaceVol side)
      (fun t p => U side t p)
      (fun t p ij => (WithLp.ofLp (β side t).val).2 p ij)
      (fun i t p => L side i t p) (hU side) (hD side)
  have hproducts (side : Bool) :=
    hcut (ASDGeometry.endKnot (K := K) side) ν hν hn side
      (a side) (β side) (ha side) (hβ side) (hstep side) (hrows side)
  obtain ⟨A, B₀, hp⟩ := select_products
    (Y := fun side => ℝ × EndBase K side → V) hproducts
  refine ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, A, B₀, ?_⟩
  intro six d old η Q side total
  obtain ⟨hAm, hA, hBm, hB, hrep, hcutSide⟩ := hp side
  have hcoord := representative_rows (τ := timeVol) (σ := spaceVol side)
    (A side) (fun t p => U side t p) (B₀ side) (fun t p => W side t p)
    (fun i t p => L side i t p) hrep (hU side)

  -- On this very product representative, identify the doubled values
  -- with the native integral before transporting the cut identities.
  obtain ⟨hsquares, hzero, hdouble⟩ := htotal side
  obtain ⟨hold, hphysical⟩ := hdouble (A side) hA hcoord
  obtain ⟨_, hη, hleft, hright, hQ, hnorm, hfull, hwindow⟩ := hcutSide
  have hbase : (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total := hphysical
  have hpair : (∫ x, Q side x ∂ρ side) = total := hfull.trans hbase
  refine ⟨hc side, hAm, hA, hBm, hB, hrep, hcoord, hold, hη,
    hleft, hright, hQ, hnorm, hsquares, hzero, hbase, hpair, ?_⟩
  intro T hT
  exact (hwindow T hT).trans hbase

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν → ∀ hn : (ν : ℝ) ≠ 0,
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V := EuclideanSpace ℝ (Fin 3)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (b : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => b q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (b : ℕ → F),
    (∀ n q, ASDGeometry.hodgeAt G g q (b n q) = b n q) →
    (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (b n) q) →
    Tendsto Zn atTop (𝓝 Z) →
    ∀ (L : ∀ side, Fin 3 → Slice side) (Ln : ∀ side, ℕ → Fin 3 → Slice side),
    (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) →
    (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      Ln side n i t p = b n (endRead side (t,p))
        ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) →
    let X := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    ∀ a β : ∀ side, ℝ → X side,
    (∀ side, MemLp (a side) 2 timeVol) →
    (∀ side, MemLp (β side) 2 timeVol) →
    (∀ side t, β side t - β side 1 = ASDGeometry.endTimeSign side •
      ∫ r in Ioc 1 t, a side r ∂timeVol) →
    let U := fun side t => (WithLp.ofLp (a side t).val).1
    let W := fun side t => (WithLp.ofLp (β side t).val).1
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      ∀ i : Fin 3, U side t p i = L side i t p) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let D := (WithLp.ofLp (β side t).val).2 p
      D (1,2) - D (2,1) = L side 0 t p ∧
      D (2,0) - D (0,2) = L side 1 t p ∧
      D (0,1) - D (1,0) = L side 2 t p) →
    ∃ χ χ' : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
      ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
        let six : V → V → V₂ := fun u v =>
          WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
        let d := fun t => 1 - χ t
        let old := fun side x => six (A side x) (A side x)
        let η := fun side (x : ℝ × EndBase K side) =>
          six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
            (d x.1 • A side x)
        let Q := fun side x => inner ℝ (η side x) (J (η side x))
        ∀ side,
          let total := ∫ q in R side, ‖Z q‖ ^ 2 ∂μ
          ActualUncutEndRead S side (c side) ∧
          StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
          StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            A side (t,p) = U side t p ∧ B₀ side (t,p) = W side t p) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
          MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
          (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
          (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
          Integrable (Q side) (ρ side) ∧
          Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
          total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (R side)), Z q = 0) ↔ L side = 0) ∧
          (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
          (∫ x, Q side x ∂ρ side) = total ∧
          (∀ T ≥ (7 : ℝ) / 4,
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total) := both_closed_end_profiles_preserve_their_actual_square_integrals.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
