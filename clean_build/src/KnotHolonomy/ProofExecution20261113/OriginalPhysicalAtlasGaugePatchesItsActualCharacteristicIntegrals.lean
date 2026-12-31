import KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasSuppliesItsActualCharacteristicGaugeReads
import KnotHolonomy.ProofExecution20261113.OriginalCharacteristicPatchesKeepTheirActualOrientedChartValues

noncomputable section

open Set Filter Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasGaugePatchesItsActualCharacteristicIntegrals

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2701 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0) ∧
        let gauge4 := g
        let inverse4 := h
        let gauge2 := axisPhase
        (
            let E4 := EuclideanSpace ℝ (Fin 4);
            let K := Matrix (Fin 2) (Fin 2) ℂ;
            let OneForm := Fin 4 → E4 → K;
            let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
            let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
            let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
            let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
            let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              da A i j x + A i x * A j x - A j x * A i x;
            let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
              C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
            let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              A i x * A j x - A j x * A i x;
            let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
            let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
            let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
                - B j x * a A B i x + a A B i x * B j x;
            let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (2 • cyc (a A B) (F B) i j k x +
                cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
            let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              Matrix.trace (B i x * a A B j x - B j x * a A B i x);
            let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
            let dT := fun (A B : OneForm) (x : E4) =>
              dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
            let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
              (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
            let E3 := EuclideanSpace ℝ (Fin 3);
            let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
            let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
            let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
            ∃ form : OneForm → OneForm → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ,
              (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
              ∀ (c : I) (V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (χ η : E4 → ℝ),
                let O := U c
                let g := gauge4 c
                let h := inverse4 c
                IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
                ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
                let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
                let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  g x * pull C i x * h x - d i g x * h x;
                let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
                let patchSrc := fun (C D : OneForm) i x =>
                  (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
                let A₀ := patch A Acommon;
                let B₀ := patch B Bcommon;
                let A' := patchSrc A Acommon;
                let B' := patchSrc B Bcommon;
                (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
                (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
                (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
                (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
                (∀ x ∈ O, ∀ v : Fin 3 → E4,
                  η (q x) * normChar (form A' B' x v) =
                    η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
                (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                  (∫ x in D, η (q x) * density A' B' x) =
                    sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
                ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
                  IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                  ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                  EqOn (q ∘ src) (dst ∘ ψ) U →
                  let left := fun z : E3 => η (q (src z)) *
                    normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
                  let right := fun z : E3 => η (dst z) *
                    normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
                  (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                  ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                    (sign = 1 ∨ sign = -1) →
                    (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                    (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧ (
            let E2 := EuclideanSpace ℝ (Fin 2)
            let OneForm := Fin 2 → E2 → ℂ
            let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
            let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
            let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
            let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
            let E1 := EuclideanSpace ℝ (Fin 1)
            let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
            let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
            let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
              firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
            ∀ (c : I) (V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (χ η : E2 → ℝ),
              let O := Oaxis c
              let g := gauge2 c
              IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
              ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
              let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
              let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
                  d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
              let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
              let patchSrc := fun (C D : OneForm) i x =>
                (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
              let A₀ := patch A Acommon
              let B₀ := patch B Bcommon
              let A' := patchSrc A Acommon
              let B' := patchSrc B Bcommon
              (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
              (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
              (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
              (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
              (∀ x ∈ O, ∀ v : E2,
                η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
              (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                (sign = 1 ∨ sign = -1) →
                (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                (∫ x in D, η (q x) * density A' B' x) =
                  sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
              ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
                IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                EqOn (q ∘ src) (dst ∘ ψ) U →
                let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
                let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
                (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                  (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        )


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Use the same physical atlas gauges for the rank-two and axis characteristic
patches, with one transgression form in all rank-two charts. -/
theorem the_same_physical_atlas_gauge_patches_its_actual_characteristic_integrals :
    ExpectedWholeB2701.{u} := by
  delta ExpectedWholeB2701
  intro E E2 A V Op Mat b toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase⟩ :=
    OriginalCoarseAtlasSuppliesItsActualCharacteristicGaugeReads.the_same_coarse_atlas_supplies_its_actual_characteristic_gauge_reads.{u}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan χ η overlap rechart changeFrame
      radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
      hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  refine ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, ?_⟩
  let patches :=
    OriginalCharacteristicPatchesKeepTheirActualOrientedChartValues.the_same_characteristic_patches_keep_their_actual_oriented_chart_values
  obtain ⟨form, hForm, hPatch4⟩ := patches.1
  refine ⟨⟨form, hForm, ?_⟩, ?_⟩
  · intro i W q A₄ B₄ Acommon Bcommon χ₄ η₄ O g h hW hMap hq hAB hCommon hχ hη
    obtain ⟨hg, hh, hInv⟩ := hMatrixGauge i
    exact hPatch4 O W q A₄ B₄ Acommon Bcommon g h χ₄ η₄
      (hSets i).2.1 hW hMap hq hAB hCommon hg hh
      (fun x hx => ⟨(hInv x hx).1, (hInv x hx).2.1⟩) hχ hη
  · intro Eaxis OneForm e d curv firstChern Eface b density rel
      i W q A₂ B₂ Acommon Bcommon χ₂ η₂ O g hW hMap hq hAB hCommon hχ hη
    exact patches.2 O W q A₂ B₂ Acommon Bcommon g χ₂ η₂
      (hAxis i).1 hW hMap hq hAB hCommon (hAxisPhase i).1 hχ hη


end KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasGaugePatchesItsActualCharacteristicIntegrals
