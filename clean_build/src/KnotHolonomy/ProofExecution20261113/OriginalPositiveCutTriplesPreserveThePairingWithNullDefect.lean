import KnotHolonomy.ProofExecution20261113.OriginalCutTriplesCarryANullPhysicalDefect
import KnotHolonomy.ProofExecution20261113.OriginalCutClosedEndProfilesGlueToThePositiveBody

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
open OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
open OriginalTwoCutEndsPreserveTheActualSelfDualPairing
open OriginalTwoUncutEndsGlueToTheirActualBody

open OriginalCutTriplesCarryANullPhysicalDefect
open OriginalCutClosedEndProfilesGlueToThePositiveBody

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveCutTriplesPreserveThePairingWithNullDefect

universe u

/-- Fix the representatives before taking any approximations. The signed
    coordinates for the sequence and the limit use the same cut, and the
    null defect is transported through the same two cylinder maps. -/
theorem positive_cut_triples_preserve_the_pairing_with_null_defect :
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
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ Zpos : Lp V₂ 2 μ,
    (∀ᵐ q ∂μ, ∀ i : Fin 6, Zpos q i = (if i.val < 3 then τ q else 1) * Z q i) →
    (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) →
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
        (∀ side,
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
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
        let C := nativeCore G
        let j := fun side (w : NativeEndCylinder K side) => (c side w).val
        ∃ h : P → V₂,
          MemLp h 2 μ ∧
          (∀ q ∈ C, h q = Zpos q) ∧
          (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
          (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
          (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
          (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
          (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
            let body := fun q => inner ℝ (Zpos q) (J (a q))
            let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
            Integrable body (μ.restrict C) ∧
            (∀ e, Integrable (tail e) (ρ e)) ∧
            (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
              (∫ q in C, body q ∂μ) +
                ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
          (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
            h (j e w) = old e (endTimeProduct K e w)) ∧
          (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
          (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
            ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) ∧
          Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
          (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
          ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
          let V₁ := EuclideanSpace ℝ (Fin 4)
          ∀ v : ℕ → Lp V₂ 2 μ,
          ∀ δ : ℕ → Lp V₁ 2 μ, Tendsto δ atTop (𝓝 0) →
          ∀ An Bn Cn : ∀ e, ℕ → ℝ × EndBase K e → V,
          (∀ e n, MemLp (An e n) 2 (ρ e)) →
          (∀ e n, MemLp (Bn e n) 2 (ρ e)) →
          (∀ e n, MemLp (Cn e n) 2 (ρ e)) →
          (∀ e, Tendsto (fun n => ∫ x, ‖An e n x - Cn e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
          (∀ e, Tendsto (fun n => ∫ x, ‖An e n x - A e x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          (∀ e, Tendsto (fun n => ∫ x, ‖Bn e n x - B₀ e x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          let f := fun e n (x : ℝ × EndBase K e) =>
            six (d x.1 • An e n x - (ASDGeometry.endTimeSign e * χ' x.1) • Bn e n x)
              (d x.1 • An e n x)
          let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (An e n x - Cn e n x)
          (∀ e n, MemLp (f e n) 2 (ρ e)) ∧
          (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) ∧
          (∀ e n, MemLp (E e n) 2 (ρ e)) ∧
          (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) ∧
          (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) ∧
          ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
            (∀ n, MemLp (u n) 2 μ) ∧
            (∀ n, ∀ q ∈ C, u n q = v n q) ∧
            (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
            (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
            (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
            (∀ n, Integrable (D n) μ) ∧
            (∀ n q, 0 ≤ D n q) ∧
            Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
            (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
            (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
              ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
            (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
              u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict C, u n q = v n q) ∧
            (∀ n, ∀ᵐ q ∂μ,
              (q ∈ C → u n q = v n q ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
              (∀ e w, q = j e w → u n q = f e n (endTimeProduct K e w) ∧
                D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n q‖ ^ 2 +
                  ‖E e n (endTimeProduct K e w)‖ ^ 2))) ∧
            (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
              2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
            (∀ n, (∫ q, D n q ∂μ) ≤ 2 * ‖δ n‖ ^ 2 +
              (2 * (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) +
               2 * (∫ x, ‖E true n x‖ ^ 2 ∂ρ true))) ∧
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z‖ ^ 2)) := by
  classical
  intro K disk ν omega S hG hν hn G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ timeVol spaceVol ρ Slice R c frame z endRead hc hPres hFrame
    V₂ V perm J F e readZero Z Zn b hSelf hZn hZ L Ln hL hLn
    X a β ha hβ hstep U W hU hD τ Zpos hcoords hZself

  obtain ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, A, B₀, hfixed⟩ :=
    cut_closed_end_profiles_glue_to_the_positive_body
      S hG hν hn c frame hc hPres hFrame Z Zn b hSelf hZn hZ
      L Ln hL hLn a β ha hβ hstep hU hD Zpos hcoords hZself
  refine ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, A, B₀, ?_⟩
  intro six d old η Q
  obtain ⟨hsides, hglobal⟩ := hfixed
  refine ⟨hsides, ?_⟩
  intro C j
  obtain ⟨h, hh, hhC, hhR, hp, hread, hcross, hsplit, hlow, hfar,
    hregion, hint, henergy, hiff, _, _, happrox⟩ := hglobal
  refine ⟨h, hh, hhC, hhR, hp, hread, hcross, hsplit, hlow, hfar,
    hregion, hint, henergy, hiff, ?_⟩
  intro V₁ v δ hδ An Bn Cn hAn hBn hCn hAC hv hA hB f E
  obtain ⟨hf, hf0, hE, hE0, hElim, u, D, hu, huC, huR, hpres, hur,
    hDi, hnonneg, hDlim, hDC, hDR, hzero, hac, hphysical, hproduct, hbound⟩ :=
    cut_triples_carry_a_null_physical_defect S hG c hc χ χ' hχ.continuous hcont
      hrange hlo hhi v δ hδ An Bn Cn hAn hBn hCn hAC
  refine ⟨hf, hf0, hE, hE0, hElim, u, D, hu, huC, huR, hpres, hur,
    hDi, hnonneg, hDlim, hDC, hDR, hzero, hac, hphysical, hproduct, hbound, ?_⟩
  exact happrox u (fun n q => v n q) An Bn hu (fun n => Lp.memLp (v n))
    hAn hBn hac (fun side n => hur n side) hv hA hB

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
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ Zpos : Lp V₂ 2 μ,
    (∀ᵐ q ∂μ, ∀ i : Fin 6, Zpos q i = (if i.val < 3 then τ q else 1) * Z q i) →
    (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) →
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
        (∀ side,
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
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
        let C := nativeCore G
        let j := fun side (w : NativeEndCylinder K side) => (c side w).val
        ∃ h : P → V₂,
          MemLp h 2 μ ∧
          (∀ q ∈ C, h q = Zpos q) ∧
          (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
          (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
          (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
          (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
          (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
            let body := fun q => inner ℝ (Zpos q) (J (a q))
            let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
            Integrable body (μ.restrict C) ∧
            (∀ e, Integrable (tail e) (ρ e)) ∧
            (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
              (∫ q in C, body q ∂μ) +
                ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
          (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
            h (j e w) = old e (endTimeProduct K e w)) ∧
          (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
          (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
            ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) ∧
          Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
          (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
          ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
          let V₁ := EuclideanSpace ℝ (Fin 4)
          ∀ v : ℕ → Lp V₂ 2 μ,
          ∀ δ : ℕ → Lp V₁ 2 μ, Tendsto δ atTop (𝓝 0) →
          ∀ An Bn Cn : ∀ e, ℕ → ℝ × EndBase K e → V,
          (∀ e n, MemLp (An e n) 2 (ρ e)) →
          (∀ e n, MemLp (Bn e n) 2 (ρ e)) →
          (∀ e n, MemLp (Cn e n) 2 (ρ e)) →
          (∀ e, Tendsto (fun n => ∫ x, ‖An e n x - Cn e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
          (∀ e, Tendsto (fun n => ∫ x, ‖An e n x - A e x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          (∀ e, Tendsto (fun n => ∫ x, ‖Bn e n x - B₀ e x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
          let f := fun e n (x : ℝ × EndBase K e) =>
            six (d x.1 • An e n x - (ASDGeometry.endTimeSign e * χ' x.1) • Bn e n x)
              (d x.1 • An e n x)
          let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (An e n x - Cn e n x)
          (∀ e n, MemLp (f e n) 2 (ρ e)) ∧
          (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) ∧
          (∀ e n, MemLp (E e n) 2 (ρ e)) ∧
          (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) ∧
          (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) ∧
          ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
            (∀ n, MemLp (u n) 2 μ) ∧
            (∀ n, ∀ q ∈ C, u n q = v n q) ∧
            (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
            (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
            (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
            (∀ n, Integrable (D n) μ) ∧
            (∀ n q, 0 ≤ D n q) ∧
            Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
            (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
            (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
              ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
            (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
              u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict C, u n q = v n q) ∧
            (∀ n, ∀ᵐ q ∂μ,
              (q ∈ C → u n q = v n q ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
              (∀ e w, q = j e w → u n q = f e n (endTimeProduct K e w) ∧
                D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n q‖ ^ 2 +
                  ‖E e n (endTimeProduct K e w)‖ ^ 2))) ∧
            (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
              2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
            (∀ n, (∫ q, D n q ∂μ) ≤ 2 * ‖δ n‖ ^ 2 +
              (2 * (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) +
               2 * (∫ x, ‖E true n x‖ ^ 2 ∂ρ true))) ∧
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z‖ ^ 2)) := positive_cut_triples_preserve_the_pairing_with_null_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPositiveCutTriplesPreserveThePairingWithNullDefect
