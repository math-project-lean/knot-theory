import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Comap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

universe u v w z s t r

section
open Set Function Filter MeasureTheory ContinuousLinearMap Manifold
open scoped Topology NNReal ENNReal BigOperators ContDiff Manifold InnerProductSpace
def original_full_cover_body_and_two_actual_ends_admit_one_finite_smooth_square_partitionExpected : Prop :=
∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ M]
    (ι : Type v) (K : Set M) (body : ι → Set M) (tail far : Bool → Set M),
  IsCompact K → K ⊆ ⋃ j, body j →
  (∀ j, IsOpen (body j) ∧ IsCompact (closure (body j))) →
  (∀ b, IsOpen (tail b) ∧ IsClosed (far b) ∧ far b ⊆ tail b ∧ Disjoint K (far b)) →
  Disjoint (far false) (far true) →
  (K ∪ ⋃ b, tail b) = univ →
  IsCompact ((interior (far false) ∪ interior (far true))ᶜ) →
  ∃ (q : ℕ) (site : Fin q → ι) (χ : (Fin q ⊕ Bool) → M → ℝ),
    (∀ i, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
    (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
    (∀ x, (∑ i : Fin q ⊕ Bool, χ i x ^ 2) = 1) ∧
    (∀ j, tsupport (χ (.inl j)) ⊆ body (site j) ∧ HasCompactSupport (χ (.inl j))) ∧
    (∀ b, tsupport (χ (.inr b)) ⊆ tail b) ∧
    (∀ b x, x ∈ far b → ∀ i, χ i x = if i = .inr b then 1 else 0) ∧
    ∀ x ∈ interior (far false) ∪ interior (far true), ∀ i,
      (χ i) =ᶠ[nhds x] fun _ => χ i x
end

section
open Set Function Filter MeasureTheory ContinuousLinearMap Manifold
open scoped Topology NNReal ENNReal BigOperators ContDiff Manifold InnerProductSpace
def original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_returnExpected : Prop :=
∀ (M : Type u) (N : Type v) [MeasurableSpace M] [MeasurableSpace N]
    (μ : Measure M) (F : Type w) (G : Type z)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
  ∀ (e : N → M), MeasurableEmbedding e →
  let ν := Measure.comap e μ;
  ∀ (χ : M → ℝ), Measurable χ → (∀ x, |χ x| ≤ 1) → (∀ x ∉ range e, χ x = 0) →
  ∀ (B : N → F →L[ℝ] G) (C : N → G →L[ℝ] F) (b c : ℝ),
    0 ≤ b → 0 ≤ c → AEStronglyMeasurable B ν → AEStronglyMeasurable C ν →
    (∀ᵐ x ∂ν, ‖B x‖ ≤ b ∧ ‖C x‖ ≤ c ∧
      (C x).comp (B x) = ContinuousLinearMap.id ℝ F ∧
      (B x).comp (C x) = ContinuousLinearMap.id ℝ G) →
  MeasurePreserving e ν (μ.restrict (range e)) ∧
  (∀ s : Set N, MeasurableSet s → ν s = μ (e '' s)) ∧
  let X := Lp F 2 μ;
  let Y := Lp G 2 ν;
  ∃ (read : X →L[ℝ] Y) (ret : Y →L[ℝ] X)
    (sq : X →L[ℝ] X) (sqc : Y →L[ℝ] Y),
    ‖read‖ ≤ b ∧ ‖ret‖ ≤ c ∧ ‖sq‖ ≤ 1 ∧ ‖sqc‖ ≤ 1 ∧
    (∀ f : X, (fun x => read f x) =ᵐ[ν] fun x => χ (e x) • B x (f (e x))) ∧
    (∀ g : Y, (fun x => ret g (e x)) =ᵐ[ν] fun x => χ (e x) • C x (g x)) ∧
    (∀ g : Y, (fun x => ret g x) =ᵐ[μ.restrict (range e)ᶜ] 0) ∧
    (∀ f : X, (fun x => sq f x) =ᵐ[μ] fun x => (χ x ^ 2) • f x) ∧
    (∀ g : Y, (fun x => sqc g x) =ᵐ[ν] fun x => (χ (e x) ^ 2) • g x) ∧
    ret.comp read = sq ∧ read.comp ret = sqc
end

section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise
def original_native_body_slot_uses_the_actual_riesz_parametrices_in_its_physical_carriersExpected : Prop :=
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U K : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      (∃ c > 0, ∀ u v : S1,
        (P u = J v → ∃ z : S2, I21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖)) ∧
        (Pstar u = J v → ∃ z : S2, I21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖))) ∧
      (∀ R : ℕ, 0 < R →
        let modes := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))
        ∃ (F10 : S1 →L[ℝ] H) (F21 : S2 →L[ℝ] S1),
          FiniteDimensional ℝ F10.range ∧ FiniteDimensional ℝ F21.range ∧
          (∀ (u : S1) (r : I) (k : Fin 4 → ℤ),
            fc (F10 u) r k = if k ∈ modes then fc (J u) r k else 0) ∧
          (∀ (z : S2) (j : Option (Fin 4)) (r : I) (k : Fin 4 → ℤ),
            fc (WithLp.ofLp (F21 z : W1) j) r k =
              if k ∈ modes then fc (WithLp.ofLp (I21 z : W1) j) r k else 0) ∧
          ‖J - F10‖ ≤ (R : ℝ)⁻¹ ∧ ‖I21 - F21‖ ≤ (R : ℝ)⁻¹) ∧
    ∃ (GS GT : H →L[ℝ] S2) (RL RR : H →L[ℝ] S1),
      (∀ (f : H) (v : S1), inner ℝ (P (I21 (GS f))) (P v) +
        inner ℝ (J (I21 (GS f))) (J v) = inner ℝ f (J v)) ∧
      (∀ (f : H) (v : S1), inner ℝ (Pstar (I21 (GT f))) (Pstar v) +
        inner ℝ (J (I21 (GT f))) (J v) = inner ℝ f (J v)) ∧
      (∀ (y : H) (v : S1), inner ℝ (P (RL y)) (P v) +
        inner ℝ (J (RL y)) (J v) = inner ℝ y (P v)) ∧
      (∀ y : H, J (RR y) = Pstar (I21 (GT y))) ∧
      let EX := ContinuousLinearMap.id ℝ S1 - RL.comp P
      let EY := ContinuousLinearMap.id ℝ H - P.comp RR
      EX = I21.comp (GS.comp J) ∧ EY = J.comp (I21.comp GT) ∧
      IsCompactOperator (EX : S1 → S1) ∧ IsCompactOperator (EY : H → H) ∧
      ∀ (Xe : Type u) (Ye : Type v)
        [NormedAddCommGroup Xe] [NormedSpace ℝ Xe]
        [NormedAddCommGroup Ye] [NormedSpace ℝ Ye],
      ∀ (iv : S1 ≃L[ℝ] Xe) (ov : H ≃L[ℝ] Ye),
      let Pe := ov.toContinuousLinearMap.comp (P.comp iv.symm.toContinuousLinearMap);
      let RLₑ := iv.toContinuousLinearMap.comp (RL.comp ov.symm.toContinuousLinearMap);
      let RRₑ := iv.toContinuousLinearMap.comp (RR.comp ov.symm.toContinuousLinearMap);
      let EXₑ := ContinuousLinearMap.id ℝ Xe - RLₑ.comp Pe;
      let EYₑ := ContinuousLinearMap.id ℝ Ye - Pe.comp RRₑ;
      EXₑ = iv.toContinuousLinearMap.comp (EX.comp iv.symm.toContinuousLinearMap) ∧
      EYₑ = ov.toContinuousLinearMap.comp (EY.comp ov.symm.toContinuousLinearMap) ∧
      IsCompactOperator (EXₑ : Xe → Xe) ∧ IsCompactOperator (EYₑ : Ye → Ye)
end

section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
def original_native_two_end_slots_use_the_actual_shifted_rc_cylinder_inversesExpected : Prop :=
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let D := fun s : Bool =>
    nativeClosedGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth

  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
    ∀ (delta : ℝ), 0 < delta → delta < eta / 2 →
    ∀ (sig : Bool → ℝ), (∀ s, sig s = 1 ∨ sig s = -1) →
    let shift := fun s : Bool => if s then (0 : ℝ) else -delta
    let kap := fun s : Bool => if s then eta else delta
    ∀ s : Bool,
      (∀ v : (T s).domain,
        kap s * ‖(v : E)‖ ≤ ‖T s v + shift s • (v : E)‖) ∧
      (∀ a : ℝ, |a| < kap s →
        ∃ Q : E →L[ℝ] E,
          ‖Q‖ ≤ (kap s - |a|)⁻¹ ∧
          (∀ f : E, (Q f, f + (a - shift s) • Q f) ∈ (T s).graph) ∧
          (∀ u v : E, (u,v) ∈ (T s).graph → Q (v + (shift s - a) • u) = u)) ∧
      ∃ X : ClosedSubmodule ℝ (L × L × L),
        (∀ v : L × L × L, v ∈ X.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
          (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ (T s).graph)) ∧
        ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
          (∀ v : X, let u := (v : L × L × L)
            P v = sig s • u.2.1 + u.2.2 + shift s • u.1) ∧
          R.comp P = ContinuousLinearMap.id ℝ X ∧
          P.comp R = ContinuousLinearMap.id ℝ L ∧
          (∀ f : L, let v := (R f : L × L × L)
            ‖v.1‖ ≤ (kap s)⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
            ‖v.2.2 + shift s • v.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
          ∀ (Xe : Type u) (Ye : Type v)
            [NormedAddCommGroup Xe] [NormedSpace ℝ Xe]
            [NormedAddCommGroup Ye] [NormedSpace ℝ Ye],
          ∀ (iv : X ≃L[ℝ] Xe) (ov : L ≃L[ℝ] Ye),
          let Pe := ov.toContinuousLinearMap.comp (P.comp iv.symm.toContinuousLinearMap);
          let Re := iv.toContinuousLinearMap.comp (R.comp ov.symm.toContinuousLinearMap);
          Re.comp Pe = ContinuousLinearMap.id ℝ Xe ∧ Pe.comp Re = ContinuousLinearMap.id ℝ Ye ∧
          (∀ y : Ye, iv.symm (Re y) = R (ov.symm y)) ∧
          ‖Re‖ ≤ ‖iv.toContinuousLinearMap‖ * ‖R‖ * ‖ov.symm.toContinuousLinearMap‖
end

section
open Set Function Filter ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace Topology MeasureTheory
def original_literal_chart_graph_values_supply_both_compact_commutator_equationsExpected : Prop :=
    ∀ (H : Type u) (J : Type v) (Hc : Type w) (Jc : Type z)
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      [NormedAddCommGroup J] [NormedSpace ℝ J]
      [NormedAddCommGroup Hc] [NormedSpace ℝ Hc]
      [NormedAddCommGroup Jc] [NormedSpace ℝ Jc],
    ∀ (X : ClosedSubmodule ℝ (H × J)) (Xc : ClosedSubmodule ℝ (Hc × Jc))
      (core : Set X) (corec : Set Xc),
      Dense core → Dense corec →
    ∀ (read : H →L[ℝ] Hc) (ret : Hc →L[ℝ] H)
      (readDeriv : J →L[ℝ] Jc) (retDeriv : Jc →L[ℝ] J)
      (readCut : H →L[ℝ] Jc) (retCut : Hc →L[ℝ] J)
      (square : H →L[ℝ] H) (squarec : Hc →L[ℝ] Hc),
      ret.comp read = square → read.comp ret = squarec →
      (∀ u : X, u ∈ core →
        (read (u : H × J).1, readDeriv (u : H × J).2 + readCut (u : H × J).1) ∈ Xc.toSubmodule) →
      (∀ v : Xc, v ∈ corec →
        (ret (v : Hc × Jc).1, retDeriv (v : Hc × Jc).2 + retCut (v : Hc × Jc).1) ∈ X.toSubmodule) →
    ∃ (readGraph : X →L[ℝ] Xc) (retGraph : Xc →L[ℝ] X),
      (∀ u : X, (readGraph u : Hc × Jc) =
        (read (u : H × J).1, readDeriv (u : H × J).2 + readCut (u : H × J).1)) ∧
      (∀ v : Xc, (retGraph v : H × J) =
        (ret (v : Hc × Jc).1, retDeriv (v : Hc × Jc).2 + retCut (v : Hc × Jc).1)) ∧
      (∀ u : X, (retGraph (readGraph u) : H × J).1 = square (u : H × J).1) ∧
      (∀ v : Xc, (readGraph (retGraph v) : Hc × Jc).1 = squarec (v : Hc × Jc).1) ∧
      (Function.Injective (fun u : X => (u : H × J).1) →
        ∀ S : X →L[ℝ] X, (∀ u : X, (S u : H × J).1 = square (u : H × J).1) →
          retGraph.comp readGraph = S) ∧
      ∀ (Z : Type s) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
      ∀ (Jg : X →L[ℝ] Z) (Jh : Xc →L[ℝ] Z) (Dg : Z →L[ℝ] Jc) (Dh : Z →L[ℝ] J),
        IsCompactOperator (Jg : X → Z) → IsCompactOperator (Jh : Xc → Z) →
        (∀ u : X, readCut (u : H × J).1 = Dg (Jg u)) →
        (∀ v : Xc, retCut (v : Hc × Jc).1 = Dh (Jh v)) →
      let Q := (ContinuousLinearMap.snd ℝ H J).comp X.toSubmodule.subtypeL;
      let Qc := (ContinuousLinearMap.snd ℝ Hc Jc).comp Xc.toSubmodule.subtypeL;
      readDeriv.comp Q = Qc.comp readGraph - Dg.comp Jg ∧
      Q.comp retGraph = retDeriv.comp Qc + Dh.comp Jh ∧
      IsCompactOperator ((Dg.comp Jg : X →L[ℝ] Jc) : X → Jc) ∧
      IsCompactOperator ((Dh.comp Jh : Xc →L[ℝ] J) : Xc → J)
end

section
open Set Function Filter MeasureTheory ContinuousLinearMap Manifold
open scoped Topology NNReal ENNReal BigOperators ContDiff Manifold InnerProductSpace
def original_partition_assembling_literal_physical_charts_has_two_compact_defects_and_the_same_weighted_indexExpected : Prop :=
∀ (M : Type u) [MeasurableSpace M] (μ : Measure M)
    (F : Type v) (G : Type w) (X : Type z) (q : ℕ)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X],
  let I := Fin q ⊕ Bool;
  let H := Lp F 2 μ;
  let Y := Lp G 2 μ;
  ∀ (XL YL Z : I → Type s)
    [∀ i, NormedAddCommGroup (XL i)] [∀ i, NormedSpace ℝ (XL i)]
    [∀ i, NormedAddCommGroup (YL i)] [∀ i, NormedSpace ℝ (YL i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)],
  ∀ (Xw : Type t) (Yw : Type r)
    [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    [NormedAddCommGroup Yw] [NormedSpace ℝ Yw] [CompleteSpace Yw],
  ∀ (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw) (value : X →L[ℝ] H)
    (core : Set X) (coreL : (i : I) → Set (XL i)),
    Function.Injective value → Dense core → (∀ i, Dense (coreL i)) →
  ∀ (χ : I → M → ℝ), (∀ i, Measurable (χ i)) → (∀ i x, |χ i x| ≤ 1) →
    (∀ x, (∑ i : I, χ i x ^ 2) = 1) →
  ∀ (P₀ C : X →L[ℝ] Y) (P : (i : I) → XL i →L[ℝ] YL i)
    (sIn : (i : I) → X →L[ℝ] XL i) (sOut : (i : I) → XL i →L[ℝ] X)
    (tIn : (i : I) → Y →L[ℝ] YL i) (tOut : (i : I) → YL i →L[ℝ] Y)
    (A B : (i : I) → YL i →L[ℝ] XL i)
    (Jg : (i : I) → X →L[ℝ] Z i) (Jh : (i : I) → XL i →L[ℝ] Z i)
    (Dg : (i : I) → Z i →L[ℝ] YL i) (Dh : (i : I) → Z i →L[ℝ] Y),
    (∀ i u, u ∈ core → (fun x => value (sOut i (sIn i u)) x) =ᵐ[μ]
      fun x => (χ i x ^ 2) • value u x) →
    (∀ i f, (fun x => tOut i (tIn i f) x) =ᵐ[μ] fun x => (χ i x ^ 2) • f x) →
    (∀ i u, u ∈ core → tIn i (P₀ u) = P i (sIn i u) - Dg i (Jg i u)) →
    (∀ i v, v ∈ coreL i → P₀ (sOut i v) = tOut i (P i v) + Dh i (Jh i v)) →
    (∀ i, IsCompactOperator (Jg i : X → Z i) ∧ IsCompactOperator (Jh i : XL i → Z i)) →
    IsCompactOperator (C : X → Y) →
  let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (A i).comp (P i);
  let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (P i).comp (B i);
    (∀ j : Fin q, IsCompactOperator (EX (.inl j) : XL (.inl j) → XL (.inl j)) ∧
      IsCompactOperator (EY (.inl j) : YL (.inl j) → YL (.inl j))) →
    (∀ b : Bool, A (.inr b) = B (.inr b) ∧
      (A (.inr b)).comp (P (.inr b)) = ContinuousLinearMap.id ℝ (XL (.inr b)) ∧
      (P (.inr b)).comp (B (.inr b)) = ContinuousLinearMap.id ℝ (YL (.inr b))) →
  let Ag := ∑ i : I, (sOut i).comp ((A i).comp (tIn i));
  let Bg := ∑ i : I, (sOut i).comp ((B i).comp (tIn i));
  let Q := P₀ + C;
  let DX := ContinuousLinearMap.id ℝ X - Ag.comp Q;
  let DY := ContinuousLinearMap.id ℝ Y - Q.comp Bg;
  let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap);
  let Aw := SX.toContinuousLinearMap.comp (Ag.comp TY.symm.toContinuousLinearMap);
  let Bw := SX.toContinuousLinearMap.comp (Bg.comp TY.symm.toContinuousLinearMap);
    (∀ u : X, ∑ i : I, value (sOut i (sIn i u)) = value u) ∧
    (∀ f : Y, ∑ i : I, tOut i (tIn i f) = f) ∧
    DX = (∑ i : I, ((sOut i).comp ((EX i).comp (sIn i)) +
      (sOut i).comp ((A i).comp ((Dg i).comp (Jg i))))) - Ag.comp C ∧
    DY = (∑ i : I, ((tOut i).comp ((EY i).comp (tIn i)) -
      ((Dh i).comp (Jh i)).comp ((B i).comp (tIn i)))) - C.comp Bg ∧
    IsCompactOperator (DX : X → X) ∧ IsCompactOperator (DY : Y → Y) ∧
    Q.IsFredholm ∧ Qw.IsFredholm ∧ Q.index = Qw.index ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ Xw - Aw.comp Qw : Xw →L[ℝ] Xw) : Xw → Xw) ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ Yw - Qw.comp Bw : Yw →L[ℝ] Yw) : Yw → Yw)
end


open Set Function Filter MeasureTheory ContinuousLinearMap Manifold
open scoped Topology NNReal ENNReal BigOperators ContDiff Manifold InnerProductSpace

def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  IO.FS.withFile "AGY29_BOUNDARIES.log" .append fun out => do
    out.putStrLn s!"AGY29:{stage}:NOT_PASS {stamp}"
    out.flush
  let out ← IO.getStderr
  out.putStrLn s!"AGY29:{stage}:NOT_PASS {stamp}"
  out.flush

run_cmd recordBoundary "MEASURE_BEGIN"

theorem original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_return :
    original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_returnExpected.{u,v,w,z} := by
  intro M N _ _ μ F G _ _ _ _ _ _ e he ν
  have hp : MeasurePreserving e ν (μ.restrict (range e)) := by
    refine ⟨he.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply he.measurable hs, Measure.comap_apply e he.injective
      (fun s hs => he.measurableSet_image.mpr hs) μ (he.measurable hs),
      image_preimage_eq_inter_range, Measure.restrict_apply hs]
  intro χ hχ hbχ hsupp B C b c hb hc hB hC hBC
  refine ⟨hp, ?_, ?_⟩
  · intro s hs
    exact Measure.comap_apply e he.injective (fun s hs => he.measurableSet_image.mpr hs) μ hs
  · exact OriginalASDPhysicalAtlasFredholmAssembly.actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_square
      M N μ ν F G e he hp χ hχ hbχ hsupp B C b c hb hc hB hC hBC

run_cmd recordBoundary "GRAPH_BEGIN"

theorem original_literal_chart_graph_values_supply_both_compact_commutator_equations :
    original_literal_chart_graph_values_supply_both_compact_commutator_equationsExpected.{u,v,w,z,s} := by
  intro H J Hc Jc _ _ _ _ _ _ _ _ X Xc core corec hd hdc
    read ret rd td rc tc square squarec hr ht hcore hcorec
  run_tac liftM (recordBoundary "GRAPH_INPUTS")
  obtain ⟨LG,RG,hLG,hRG,hval,hvalc,hcomp⟩ :=
    OriginalASDPhysicalAtlasFredholmAssembly.actual_cutoff_chain_rule_lifts_coordinate_maps_on_closed_weak_graphs
      H J Hc Jc X Xc core corec hd hdc read ret rd td rc tc square squarec hr ht hcore hcorec
  run_tac liftM (recordBoundary "GRAPH_PARENT")
  refine ⟨LG,RG,hLG,hRG,hval,hvalc,hcomp,?_⟩
  intro Z _ _ Jg Jh Dg Dh hJg hJh hrc htc Q Qc
  run_tac liftM (recordBoundary "GRAPH_COMPACT")
  refine ⟨?_,?_,hJg.clm_comp Dg,hJh.clm_comp Dh⟩
  · ext u
    have h := congrArg Prod.snd (hLG u)
    change rd (u : H × J).2 = (LG u : Hc × Jc).2 - Dg (Jg u)
    rw [h, hrc]
    simp only [Prod.snd, add_sub_cancel_right]
  · ext v
    have h := congrArg Prod.snd (hRG v)
    change (RG v : H × J).2 = td (v : Hc × Jc).2 + Dh (Jh v)
    rw [h, htc]


run_cmd recordBoundary "TRANSPORT_BEGIN"

private theorem transport_two_defects
    {X : Type*} {Y : Type*} {Xe : Type*} {Ye : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Xe] [NormedSpace ℝ Xe] [NormedAddCommGroup Ye] [NormedSpace ℝ Ye]
    (P : X →L[ℝ] Y) (A B : Y →L[ℝ] X)
    (iv : X ≃L[ℝ] Xe) (ov : Y ≃L[ℝ] Ye)
    (hX : IsCompactOperator ((ContinuousLinearMap.id ℝ X - A.comp P) : X → X))
    (hY : IsCompactOperator ((ContinuousLinearMap.id ℝ Y - P.comp B) : Y → Y)) :
    let Pe := ov.toContinuousLinearMap.comp (P.comp iv.symm.toContinuousLinearMap)
    let Ae := iv.toContinuousLinearMap.comp (A.comp ov.symm.toContinuousLinearMap)
    let Be := iv.toContinuousLinearMap.comp (B.comp ov.symm.toContinuousLinearMap)
    let EX := ContinuousLinearMap.id ℝ X - A.comp P
    let EY := ContinuousLinearMap.id ℝ Y - P.comp B
    let EXe := ContinuousLinearMap.id ℝ Xe - Ae.comp Pe
    let EYe := ContinuousLinearMap.id ℝ Ye - Pe.comp Be
    EXe = iv.toContinuousLinearMap.comp (EX.comp iv.symm.toContinuousLinearMap) ∧
    EYe = ov.toContinuousLinearMap.comp (EY.comp ov.symm.toContinuousLinearMap) ∧
    IsCompactOperator (EXe : Xe → Xe) ∧ IsCompactOperator (EYe : Ye → Ye) := by
  intro Pe Ae Be EX EY EXe EYe
  run_tac liftM (recordBoundary "TRANSPORT_INPUTS")
  have hxe : EXe = iv.toContinuousLinearMap.comp (EX.comp iv.symm.toContinuousLinearMap) := by
    ext x
    simp [EXe,Ae,Pe,EX]
  run_tac liftM (recordBoundary "TRANSPORT_LEFT")
  have hye : EYe = ov.toContinuousLinearMap.comp (EY.comp ov.symm.toContinuousLinearMap) := by
    ext y
    simp [EYe,Be,Pe,EY]
  refine ⟨hxe,hye,?_,?_⟩
  · rw [hxe]
    exact (hX.comp_clm iv.symm.toContinuousLinearMap).clm_comp iv.toContinuousLinearMap
  · rw [hye]
    exact (hY.comp_clm ov.symm.toContinuousLinearMap).clm_comp ov.toContinuousLinearMap

run_cmd recordBoundary "BODY_BEGIN"

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem original_native_body_slot_uses_the_actual_riesz_parametrices_in_its_physical_carriers :
    original_native_body_slot_uses_the_actual_riesz_parametrices_in_its_physical_carriersExpected.{u,v} := by
  unfold original_native_body_slot_uses_the_actual_riesz_parametrices_in_its_physical_carriersExpected
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0
  intro T ν readBox toT H W1 W2 fc mult jet1 jet2 κ
  run_tac liftM (recordBoundary "BODY_INPUTS")
  have base := OriginalASDBodyChartParametrix.original_body_chart_real_riesz_parametrices_with_exact_compact_defects
  specialize base κ
  let δ := Classical.choose base
  have hδ : 0 < δ := (Classical.choose_spec base).1
  have hstage := (Classical.choose_spec base).2
  run_tac liftM (recordBoundary "BODY_PARENT_DELTA")
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata Aphys cov lower
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,Aper,Bper,hAper,hBper,hper,hmatch,hsmall,hmeasure,hread,
    S1,S2,hS1,hS2,hmem1,hmem2,J,I21,P,Pstar,hJ,hJval,hI21,hPval,hPsval,hgreen,hcore,
    hest,hmax,hreg,hfin,GS,GT,RL,RR,hGS,hGT,hRL,hRR,hEX,hEY,hKX,hKY⟩ :=
      hstage U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  run_tac liftM (recordBoundary "BODY_PARENT_WITNESSES")
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,Aper,Bper,hAper,hBper,hper,hmatch,hsmall,hmeasure,hread,
    S1,S2,hS1,hS2,hmem1,hmem2,J,I21,P,Pstar,hJ,hJval,hI21,hPval,hPsval,hgreen,hcore,
    hest,hmax,hreg,hfin,GS,GT,RL,RR,hGS,hGT,hRL,hRR,hEX,hEY,hKX,hKY,?_⟩
  intro Xe Ye _ _ _ _ iv ov
  exact transport_two_defects P RL RR iv ov hKX hKY


run_cmd recordBoundary "INVERSE_TRANSPORT_BEGIN"
private theorem transport_two_sided_inverse
    {X : Type*} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (hRP : R.comp P = ContinuousLinearMap.id ℝ X)
    (hPR : P.comp R = ContinuousLinearMap.id ℝ Y) :
    ∀ (Xe : Type u) (Ye : Type v)
      [NormedAddCommGroup Xe] [NormedSpace ℝ Xe]
      [NormedAddCommGroup Ye] [NormedSpace ℝ Ye],
    ∀ (iv : X ≃L[ℝ] Xe) (ov : Y ≃L[ℝ] Ye),
    let Pe := ov.toContinuousLinearMap.comp (P.comp iv.symm.toContinuousLinearMap)
    let Re := iv.toContinuousLinearMap.comp (R.comp ov.symm.toContinuousLinearMap)
    Re.comp Pe = ContinuousLinearMap.id ℝ Xe ∧ Pe.comp Re = ContinuousLinearMap.id ℝ Ye ∧
    (∀ y : Ye, iv.symm (Re y) = R (ov.symm y)) ∧
    ‖Re‖ ≤ ‖iv.toContinuousLinearMap‖ * ‖R‖ * ‖ov.symm.toContinuousLinearMap‖ := by
  intro Xe Ye _ _ _ _ iv ov Pe Re
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    change iv (R (ov.symm (ov (P (iv.symm x))))) = x
    rw [ov.symm_apply_apply]
    have h := congrArg (fun f : X →L[ℝ] X => f (iv.symm x)) hRP
    simpa using congrArg iv h
  · ext y
    change ov (P (iv.symm (iv (R (ov.symm y))))) = y
    rw [iv.symm_apply_apply]
    have h := congrArg (fun f : Y →L[ℝ] Y => f (ov.symm y)) hPR
    simpa using congrArg ov h
  · intro y
    exact iv.symm_apply_apply _
  · simpa only [mul_assoc] using le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))


private theorem extend_inverse_bundle
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : ClosedSubmodule ℝ (L × L × L) → Prop}
    {PV : (X : ClosedSubmodule ℝ (L × L × L)) → (X →L[ℝ] L) → Prop}
    {Est : (X : ClosedSubmodule ℝ (L × L × L)) → (L →L[ℝ] X) → Prop}
    {Extra : (X : ClosedSubmodule ℝ (L × L × L)) → (X →L[ℝ] L) → (L →L[ℝ] X) → Prop}
    (h : ∃ X : ClosedSubmodule ℝ (L × L × L), D X ∧
      ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
        PV X P ∧ R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ L ∧ Est X R ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧ Extra X P R) :
    ∃ X : ClosedSubmodule ℝ (L × L × L), D X ∧
      ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
        PV X P ∧ R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ L ∧ Est X R ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
    ∀ (Xe : Type u) (Ye : Type v)
      [NormedAddCommGroup Xe] [NormedSpace ℝ Xe]
      [NormedAddCommGroup Ye] [NormedSpace ℝ Ye],
    ∀ (iv : X ≃L[ℝ] Xe) (ov : L ≃L[ℝ] Ye),
    let Pe := ov.toContinuousLinearMap.comp (P.comp iv.symm.toContinuousLinearMap)
    let Re := iv.toContinuousLinearMap.comp (R.comp ov.symm.toContinuousLinearMap)
    Re.comp Pe = ContinuousLinearMap.id ℝ Xe ∧ Pe.comp Re = ContinuousLinearMap.id ℝ Ye ∧
    (∀ y : Ye, iv.symm (Re y) = R (ov.symm y)) ∧
    ‖Re‖ ≤ ‖iv.toContinuousLinearMap‖ * ‖R‖ * ‖ov.symm.toContinuousLinearMap‖ := by
  obtain ⟨X,hX,P,R,hP,hRP,hPR,he,hKX,hKY,_⟩ := h
  exact ⟨X,hX,P,R,hP,hRP,hPR,he,hKX,hKY,transport_two_sided_inverse P R hRP hPR⟩

run_cmd recordBoundary "ENDS_BEGIN"

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
theorem original_native_two_end_slots_use_the_actual_shifted_rc_cylinder_inverses :
    original_native_two_end_slots_use_the_actual_shifted_rc_cylinder_inversesExpected.{u,v} := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  run_tac liftM (recordBoundary "ENDS_INPUTS")
  have base := OriginalASDEndHessianCylinderParametrix.original_rc_shifted_cylinder_inverses_supply_both_end_slots
  run_tac liftM (recordBoundary "ENDS_CONSTANT")
  specialize base m
  run_tac liftM (recordBoundary "ENDS_ARG_m")
  specialize base hm
  run_tac liftM (recordBoundary "ENDS_ARG_hm")
  specialize base n
  run_tac liftM (recordBoundary "ENDS_ARG_n")
  specialize base hnu
  run_tac liftM (recordBoundary "ENDS_ARG_hnu")
  specialize base hlarge
  run_tac liftM (recordBoundary "ENDS_ARG_hlarge")
  specialize base z₀
  run_tac liftM (recordBoundary "ENDS_ARG_z₀")
  specialize base lambda
  run_tac liftM (recordBoundary "ENDS_ARG_lambda")
  specialize base hlo
  run_tac liftM (recordBoundary "ENDS_ARG_hlo")
  let eta := Classical.choose base
  have heta : 0 < eta := (Classical.choose_spec base).1
  have hs := (Classical.choose_spec base).2
  run_tac liftM (recordBoundary "ENDS_CHOOSE_ETA")
  refine ⟨eta,heta,?_⟩
  intro delta hd hsmall sig hsig s
  have hh := hs delta hd hsmall sig hsig s
  run_tac liftM (recordBoundary "ENDS_SPECIALIZED")
  refine ⟨hh.1,hh.2.1,?_⟩
  exact extend_inverse_bundle hh.2.2

private theorem lp_square_sum {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Type*} [Fintype I] (χ : I → M → ℝ)
    (hχ : ∀ x, ∑ i, χ i x ^ 2 = 1) (f : Lp F 2 μ) (g : I → Lp F 2 μ)
    (hg : ∀ i, (fun x => g i x) =ᵐ[μ] fun x => χ i x ^ 2 • f x) : ∑ i, g i = f := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ g, ae_all_iff.mpr hg] with x hx hall
  calc
    (∑ i, g i) x = ∑ i, g i x := by simpa using hx
    _ = ∑ i, χ i x ^ 2 • f x := Finset.sum_congr rfl (fun i _ => hall i)
    _ = f x := by rw [← Finset.sum_smul, hχ, one_smul]

run_cmd recordBoundary "GLOBAL_BEGIN"

theorem original_partition_assembling_literal_physical_charts_has_two_compact_defects_and_the_same_weighted_index :
    original_partition_assembling_literal_physical_charts_has_two_compact_defects_and_the_same_weighted_indexExpected.{u,v,w,z,s,t,r} := by
  intro M _ μ F G X q _ _ _ _ _ _ _ _ _ I H Y XL YL Z _ _ _ _ _ _ Xw Yw _ _ _ _ _ _
    SX TY value core coreL hinj hd hdl χ hχ hbχ hpart P₀ C P sIn sOut tIn tOut A B Jg Jh Dg Dh
    hs ht hread hret hJ hC EX EY hbody hend Ag Bg Q DX DY Qw Aw Bw
  have hsum (u : X) (hu : u ∈ core) : ∑ i : I, value (sOut i (sIn i u)) = value u :=
    lp_square_sum μ χ hpart (value u) (fun i => value (sOut i (sIn i u))) (fun i => hs i u hu)
  have hsource : (∑ i : I, (sOut i).comp (sIn i)) = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
    intro u hu
    apply hinj
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sum]
      using hsum u hu
  have htarget_value (f : Y) : ∑ i : I, tOut i (tIn i f) = f :=
    lp_square_sum μ χ hpart f (fun i => tOut i (tIn i f)) (fun i => ht i f)
  have htarget : (∑ i : I, (tOut i).comp (tIn i)) = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro f
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using htarget_value f
  have hsource_value (u : X) : ∑ i : I, value (sOut i (sIn i u)) = value u := by
    have he := congrArg (fun f : X →L[ℝ] X => value (f u)) hsource
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sum] using he
  have hsource_id (u : X) : ∑ i : I, (sOut i) (sIn i u) = u := by
    have he := congrArg (fun f : X →L[ℝ] X => f u) hsource
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using he
  have assembly :=
    OriginalASDPhysicalAtlasFredholmAssembly.assembled_native_body_and_two_end_slots_have_the_exact_global_fredholm_defects
      X Y X q XL YL Z Xw Yw SX TY (ContinuousLinearMap.id ℝ X) core coreL
      (fun _ _ h => h) hd hdl P₀ C P sIn sOut tIn tOut
      (fun i => (sOut i).comp (sIn i)) (fun i => (tOut i).comp (tIn i))
      A B Jg Jh Dg Dh (fun u _ => hsource_id u) htarget_value
      (fun _ _ _ => rfl) (fun _ _ => rfl) hread hret hJ hC hbody hend
  exact ⟨hsource_value,htarget_value,assembly⟩


run_cmd recordBoundary "PARTITION_BEGIN"

theorem original_full_cover_body_and_two_actual_ends_admit_one_finite_smooth_square_partition :
    original_full_cover_body_and_two_actual_ends_admit_one_finite_smooth_square_partitionExpected.{u,v} := by
  classical
  intro M _ _ _ _ _ ι K body tail far hK hKb hb ht hdis hcover hcompact
  obtain ⟨sites, hsites⟩ := hK.elim_finite_subcover body (fun j => (hb j).1) hKb
  let q := sites.card
  let site : Fin q → ι := fun j => (sites.equivFin.symm j).1
  let U : (Fin q ⊕ Bool) → Set M
    | .inl j => body (site j) ∩ (far false)ᶜ ∩ (far true)ᶜ
    | .inr false => tail false ∩ (far true)ᶜ
    | .inr true => tail true ∩ (far false)ᶜ
  have ho : ∀ i, IsOpen (U i) := by
    rintro (j | (_ | _))
    · exact ((hb _).1.inter (ht false).2.1.isOpen_compl).inter (ht true).2.1.isOpen_compl
    · exact (ht false).1.inter (ht true).2.1.isOpen_compl
    · exact (ht true).1.inter (ht false).2.1.isOpen_compl
  have hcoverU : (univ : Set M) ⊆ ⋃ i, U i := by
    intro x _
    by_cases h0 : x ∈ far false
    · exact mem_iUnion_of_mem (.inr false) ⟨(ht false).2.2.1 h0, fun h1 => Set.disjoint_left.mp hdis h0 h1⟩
    by_cases h1 : x ∈ far true
    · exact mem_iUnion_of_mem (.inr true) ⟨(ht true).2.2.1 h1, h0⟩
    have hx : x ∈ K ∪ ⋃ b, tail b := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsites hx)
      let k : Fin q := sites.equivFin ⟨j,hj⟩
      have he : site k = j := by simp [site,k]
      exact mem_iUnion_of_mem (.inl k) ⟨⟨he.symm ▸ hxj,h0⟩,h1⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      cases b
      · exact mem_iUnion_of_mem (.inr false) ⟨hb,h1⟩
      · exact mem_iUnion_of_mem (.inr true) ⟨hb,h0⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) isClosed_univ U ho hcoverU
  have hsum (x : M) : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  let S : M → ℝ := fun x => ∑ i, ρ i x ^ 2
  have hpos (x : M) : 0 < S x := by
    have hn : ∀ i, 0 ≤ ρ i x := fun i => ρ.nonneg i x
    obtain ⟨i,hi⟩ : ∃ i, 0 < ρ i x := by
      by_contra hc
      push_neg at hc
      have hz : ∀ i, ρ i x = 0 := fun i => le_antisymm (hc i) (hn i)
      have hh := hsum x
      simp [hz] at hh
    exact (sq_pos_of_pos hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x)) (Finset.mem_univ i))
  have hS : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, ℝ) ∞ S :=
    contMDiff_finsetSum (fun i _ => (ρ i).contMDiff.pow 2)
  have hsqrt : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (S x)) :=
    fun x => (Real.contDiffAt_sqrt (hpos x).ne').comp_contMDiffAt (hS x)
  let χ : (Fin q ⊕ Bool) → M → ℝ := fun i x => ρ i x / Real.sqrt (S x)
  have hχ (i) : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, ℝ) ∞ (χ i) :=
    (ρ i).contMDiff.div₀ hsqrt (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')
  have hsupp (i) : tsupport (χ i) ⊆ U i := by
    apply Subset.trans (closure_mono ?_) (hρ i)
    intro x hx
    exact (div_ne_zero_iff.mp hx).1
  have hfar (b : Bool) (x : M) (hx : x ∈ far b) : ∀ i, ρ i x = if i = .inr b then 1 else 0 := by
    have hz : ∀ i : Fin q ⊕ Bool, i ≠ .inr b → ρ i x = 0 := by
      intro i hi
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have hu := hρ i hs
      cases b <;> rcases i with j | (_ | _) <;> simp_all [U]
    have hone : ρ (.inr b) x = 1 := by
      have h := hsum x
      rw [Finset.sum_eq_single (.inr b) (fun i _ hi => hz i hi) (by simp)] at h
      exact h
    intro i
    by_cases hi : i = .inr b
    · simpa [hi] using hone
    · simpa [hi] using hz i hi
  have hχfar (b : Bool) (x : M) (hx : x ∈ far b) : ∀ i, χ i x = if i = .inr b then 1 else 0 := by
    intro i
    have hSx : S x = 1 := by cases b <;> simp [S,hfar _ x hx]
    simp [χ,hSx,hfar b x hx i]
  refine ⟨q,site,χ,hχ,?_,?_,?_,?_,hχfar,?_⟩
  · intro i x
    refine ⟨div_nonneg (ρ.nonneg i x) (Real.sqrt_nonneg _),?_⟩
    apply (div_le_one (Real.sqrt_pos.mpr (hpos x))).mpr
    have hs : ρ i x ^ 2 ≤ S x := Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x)) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt (hpos x).le, Real.sqrt_nonneg (S x), ρ.nonneg i x]
  · intro x
    simp only [χ,div_pow,← Finset.sum_div]
    rw [Real.sq_sqrt (hpos x).le]
    exact div_self (hpos x).ne'
  · intro j
    have hsub : tsupport (χ (.inl j)) ⊆ body (site j) := fun x hx => (hsupp _ hx).1.1
    exact ⟨hsub, (hb _).2.of_isClosed_subset isClosed_closure
      (hsub.trans subset_closure)⟩
  · rintro (_ | _) x hx
    · exact (hsupp _ hx).1
    · exact (hsupp _ hx).1
  · intro x hx i
    rcases hx with hx | hx
    · filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [hχfar false y (interior_subset hy) i, hχfar false x (interior_subset hx) i]
    · filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [hχfar true y (interior_subset hy) i, hχfar true x (interior_subset hx) i]
run_cmd recordBoundary "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
