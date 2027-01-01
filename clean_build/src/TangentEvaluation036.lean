import SectionPath036
import PatchIndex036

noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Chart DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
open KnotHolonomy.Dots.SharedGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : InnerProductSpace ℝ TE09.Plane := inferInstanceAs (InnerProductSpace ℝ Axis2)
local notation "I₂" => 𝓘(ℝ, TE09.Plane)
variable {M : Type} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold I₂ ∞ M]
local notation "TM" => TangentBundle I₂ M

variable [T2Space M] [CompactSpace M]
local notation "B₀" => lowerZero M
local notation "HH" => (PD05.supportPair (B₀)).singularCohomology coeff ℚ coeff 2

theorem tangent_evaluation (T : (HH)) (A : TE09.PositiveBaseAtlas M)
    (D : TE09Data A.tangentAtlas) (f : C(M,TM)) (hf : ∀ y, f y = ⟨y,D.sectionValue y⟩)
    (c : (awQChains (TopCat.of M)).homology 2)
    (hc : ∀ (i : A.Index) (y : M) (hy : y ∈ (A.chart i).val.source),
      (PD06.absoluteRestriction (TopCat.of M) 2 {y}).hom c =
        chartPointClass 2 (A.chart i).val y hy PD04.literalPlaneTwo)
    (hT : ∀ (i : A.Index) (y : M), y ∈ (A.chart i).val.source →
      (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (lift_plane (A.chart i) y) 2).hom T = planeNormalizedClass) :
    letI : Fintype ↥D.Z := D.finite_zeros.fintype
    evalT T ((PD06.absoluteRestriction (TopCat.of (TM)) 2 (B₀)).hom
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 2).hom c)) =
      ∑ z : ↥D.Z, ((SignType.sign (D.verticalDerivative z).det : ℤ):ℚ) := by
  classical
  letI : Fintype ↥D.Z := D.finite_zeros.fintype
  have hmap : MapsTo f D.Zᶜ (B₀)ᶜ := by
    intro y hy h
    rw [hf] at h
    exact hy ((D.mem_Z y).mpr h)
  refine points_split (TopCat.of M) (TopCat.of (TM)) D.Z D.finite_zeros (B₀) f hmap c
    (evalT T) (fun z => ((SignType.sign (D.verticalDerivative z).det : ℤ):ℚ)) ?_
  intro p
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (A.cover (Set.mem_univ p.val))
  let a : TE09.SmoothBaseChart M := A.chart i
  let e : OpenPartialHomeomorph M Axis2 := a.val
  let g : Axis2 → Axis2 := a.tangentChart.coefficient D.sectionValue
  have h0 : D.sectionValue p.val = 0 := (D.mem_Z p.val).mp p.property
  have hg (y : M) (hy : y ∈ e.source) : g (e y) = a.tangentChart.frame y (D.sectionValue y) :=
    a.tangentChart.coefficient_at D.sectionValue hy
  have hp (y : M) (hy : y ∈ e.source) : f y = ⟨y,tag_back a y (g (e y))⟩ := by
    have h : tag_back a y (g (e y)) = D.sectionValue y := by
      rw [hg y hy]
      exact (a.tangentFrame y).symm_apply_apply _
    rw [h,hf]
  have hd : ∀ j : A.tangentAtlas.Index,
      ContDiffOn ℝ ∞ ((A.tangentAtlas.chart j).coefficient D.sectionValue)
        (A.tangentAtlas.chart j).base.target := D.smooth
  have hz : g (e p.val) = 0 := by rw [hg _ hi,h0,map_zero]
  have hj : Function.Bijective (fderiv ℝ g (e p.val)) := (tag_read D p.val i hi).2.2 hz |>.1
  have hs : SignType.sign (D.verticalDerivative p).det =
      SignType.sign (fderiv ℝ g (e p.val)).det := D.derivative_sign_independent p i hi
  obtain ⟨j,hit,hj₀,hc',he⟩ := patch_index T a D.Z D.finite_zeros f hmap p hi
    (hT i p.val hi) g ⟨hp,hd i,hz,hj⟩
  exact ⟨j,hit,hj₀,(hc i p.val hi).trans hc'.symm,he.trans
    (congrArg (fun t : SignType => ((t:ℤ):ℚ)) hs.symm)⟩
#print axioms tangent_evaluation
end Knot036.Two
end