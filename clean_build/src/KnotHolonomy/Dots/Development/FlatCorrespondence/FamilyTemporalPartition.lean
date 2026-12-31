import KnotHolonomy.Dots.Development.FlatCorrespondence.TemporalGaugeAffineSum
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalGerms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The actual partition-weighted temporal coefficients of the existing full
SU2 family bundle. Their genuine affine gauge transition law and local finite
spatial-weight formula are proved before any transport or trivialization claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {X T : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [ChartedSpace H X]
  [TopologicalSpace T] [ChartedSpace H' T]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup X b →* SU2))
  (φ : SmoothPartitionOfUnity ι I X univ)

/-- A constructed local temporal one-form; the actual finite support of the
spatial partition is used, without a chosen global spatial frame. -/
def familyTemporalPartitionForm (i : ι) (x : X) : TangentMatrixForm J (M := T) :=
  ∑ k ∈ φ.finsupport x, φ k x • familyTemporalAnchorForm C p ρ J i k x

omit [LocallyPathConnectedSpace X] in
theorem familyTemporalPartitionForm_apply (i : ι) (x : X) (t : T) (v : TangentSpace J t) :
    familyTemporalPartitionForm I J C p ρ φ i x t v =
      ∑ k ∈ φ.finsupport x, φ k x • familyTemporalAnchorForm C p ρ J i k x t v := by
  simp [familyTemporalPartitionForm, Finset.sum_apply]

variable [J.Boundaryless]
  (hρ : ∀ γ, MDifferentiable J 𝓘(ℝ, Matrix2) (fun t => (ρ t γ : Matrix2)))

include hρ in
/-- Genuine su2 range comes from actual temporal derivatives of the full
group transitions and the finite real-linear partition combination. -/
theorem familyTemporalPartitionForm_mem_su2 (i : ι) (x : X) (t : T) (v : TangentSpace J t) :
    familyTemporalPartitionForm I J C p ρ φ i x t v ∈ su2 := by
  rw [familyTemporalPartitionForm_apply]
  apply su2.sum_mem
  intro k hk
  exact su2.smul_mem _ (familyTemporalAnchorForm_mem_su2 C p ρ J hρ i k x t v)

include hρ in
/-- Sum-one is precisely what makes the genuine native inhomogeneous gauge
law compatible with the constructed weighted temporal coefficients. -/
theorem familyTemporalPartitionForm_gauge (i j : ι) (x : X) :
    manifoldGaugeTransform J (familyTemporalPartitionForm I J C p ρ φ i x)
      (fun t => familyRepresentationTransition C p ρ i j (x, t)) =
      familyTemporalPartitionForm I J C p ρ φ j x := by
  unfold familyTemporalPartitionForm
  rw [manifoldGaugeTransform_affine_sum J _ _ (φ.sum_finsupport x (mem_univ x))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [familyTemporalAnchorForm_gauge C p ρ J hρ i j k x]

omit [J.Boundaryless] hρ in
/-- Replacing point support by any containing finite set does not change the
actual formula; added terms have genuinely zero partition weight. -/
theorem familyTemporalPartitionForm_eq_sum (i : ι) (x : X) (s : Finset ι)
    (hs : φ.finsupport x ⊆ s) :
    familyTemporalPartitionForm I J C p ρ φ i x =
      ∑ k ∈ s, φ k x • familyTemporalAnchorForm C p ρ J i k x := by
  classical
  unfold familyTemporalPartitionForm
  apply Finset.sum_subset hs
  intro k hk hkn
  have hz : φ k x = 0 := by simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support, not_not] using hkn
  rw [hz]
  exact zero_smul ℝ (familyTemporalAnchorForm C p ρ J i k x)

omit [J.Boundaryless] hρ in
/-- On a genuine spatial patch, one fixed finite list of true time-dependent
anchor forms suffices throughout a neighborhood. Only its smooth scalar
partition weights vary in space. This is derived from actual path-word germs. -/
theorem familyTemporalPartitionForm_finite_germ
    (hφ : φ.IsSubordinate C.baseSet) (i : ι) {x : X} (hx : x ∈ C.baseSet i) :
    ∀ᶠ y in 𝓝 x, familyTemporalPartitionForm I J C p ρ φ i y =
      ∑ k ∈ φ.fintsupport x, φ k y • familyTemporalAnchorForm C p ρ J i k x := by
  classical
  have ha : ∀ᶠ y in 𝓝 x, ∀ k ∈ φ.fintsupport x,
      familyTemporalAnchorForm C p ρ J i k y = familyTemporalAnchorForm C p ρ J i k x := by
    apply (eventually_all_finset _).mpr
    intro k hk
    exact familyTemporalAnchorForm_spatial_germ C p ρ J i k
      ⟨hx, hφ k ((φ.mem_fintsupport_iff x k).mp hk)⟩
  filter_upwards [φ.eventually_finsupport_subset x, ha] with y hy hya
  rw [familyTemporalPartitionForm_eq_sum I J C p ρ φ i y _ hy]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hya k hk]

end KnotHolonomy.Dots.Development.FlatCorrespondence
