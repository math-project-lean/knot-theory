import KnotHolonomy.ProofExecution20261113.OriginalNormalTransportGivesItsEquivariantRadialGauge
import KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsSmoothVolterraTransport

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsActualEquivariantRadialGauge


set_option linter.style.haveILetI false in
theorem the_original_normal_connection_has_its_actual_equivariant_radial_gauge :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun (x : E4) => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
let mid := Set.Ioo (0 : ℝ) 1;
letI : CompactSpace (↥time) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time);
let point := Set.projIcc (0 : ℝ) 1 zero_le_one;
let Path := BoundedContinuousFunction (↥time) K;
let End := Path →L[ℝ] Path;
let start := BoundedContinuousFunction.const (↥time) (1 : K);
∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
  let D : Set E4 := {x | ‖z4 x‖ < ε};
  ∀ A : OneForm,
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) D) →
    (∀ (x : E4), x ∈ D → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
    let C := fun (s : ℝ) (x : E4) => -(read A (scale s x) (radial x));
    ∃ (V : Path →L[ℝ] End) (c : E4 → Path) (U : ℝ → E4 → K),
      (∀ (a f : Path) (t : ↥time),
        V a f t = ∫ s in 0..(t : ℝ), a (point s) * f (point s)) ∧
      ContDiffOn ℝ ∞ c D ∧
      (∀ x ∈ D, ∀ t : ↥time, c x t = C t.val x) ∧
      (∀ x ∈ D, IsUnit (1 - V (c x))) ∧
      (∀ (t : ℝ) (x : E4), U t x = Ring.inverse (1 - V (c x)) start (point t)) ∧
      (∀ x ∈ D, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
        ∀ t ∈ mid, HasDerivAt (fun s => U s x) (C t x * U t x) t) ∧
      let h := fun x => U 1 x;
      ContDiffOn ℝ ∞ h D ∧
      let A_rad : OneForm := fun i x =>
        (h x).conjTranspose * A i x * h x +
          (h x).conjTranspose * fderiv ℝ h x (b i);
      (∀ x ∈ D, ∀ t ∈ time, U t x ∈ G) ∧
      (∀ x ∈ D, ∀ s ∈ time, scale s x ∈ D ∧ ∀ t ∈ time, U t (scale s x) = U (t*s) x) ∧
      (∀ x ∈ D, fderiv ℝ h x (radial x) = C 1 x * h x ∧
        x 2 • A_rad 2 x + x 3 • A_rad 3 x = 0) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A_rad i) D) ∧
      (∀ x ∈ D, z4 x = 0 → h x = 1 ∧ A_rad 0 x = A 0 x ∧ A_rad 1 x = A 1 x) ∧
      ∀ (θ : ℝ) (τ : K), τ ∈ G →
        let rotate := RoundS4CyclicGeometry.normalRotate θ;
        (∀ x ∈ D, ∀ v : E4, read A (rotate x) (rotate v) =
          τ * read A x v * τ.conjTranspose) →
        (∀ x ∈ D, rotate x ∈ D ∧ h (rotate x) = τ * h x * τ.conjTranspose) ∧
        (∀ x ∈ D, ∀ v : E4, read A_rad (rotate x) (rotate v) =
          τ * read A_rad x v * τ.conjTranspose) := by
  intro E4 K G OneForm b z4 scale radial read time mid
  let _ : CompactSpace (↥time) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time)
  intro point Path End start ε hε hεlt D A hA hLie C
  obtain ⟨V,c,U,hV,hcSmooth,hcRead,hUnit,hInverse,hODE,hEnd⟩ :=
    OriginalNormalConnectionHasItsSmoothVolterraTransport.the_original_normal_connection_has_its_smooth_volterra_transport
      ε hε hεlt A hA hLie
  have hGauge :=
    OriginalNormalTransportGivesItsEquivariantRadialGauge.the_original_normal_transport_gives_its_equivariant_radial_gauge
      ε hε hεlt A hA hLie U hODE hEnd
  exact ⟨V,c,U,hV,hcSmooth,hcRead,hUnit,hInverse,hODE,hEnd,hGauge⟩



end KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsActualEquivariantRadialGauge
