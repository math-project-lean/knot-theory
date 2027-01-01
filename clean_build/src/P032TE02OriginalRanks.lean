import P032TE02ClosedCap
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits Manifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD04 PD05 PD06
open Geometry.GP03.OriginalEulerRanks
open CT01OriginalCT08SelectedClockReceiver
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057 TE01
attribute [local instance] quotientTopology

/-- Rescaling a proved one-dimensional identification to a retained
nonzero vector. The result sends that exact vector to positive one. -/
def normalizeLine {V : Type} [AddCommGroup V] [Module ℚ V]
    (e : V ≃ₗ[ℚ] ℚ) (w : V) (hw : w ≠ 0) : V ≃ₗ[ℚ] ℚ := by
  have en : e w ≠ 0 := fun h => hw (e.injective (h.trans (map_zero e).symm))
  let f : ℚ →ₗ[ℚ] ℚ := (e w)⁻¹ • LinearMap.id
  have fi : Function.Injective f := by
    intro a b h
    change (e w)⁻¹ * a = (e w)⁻¹ * b at h
    exact mul_left_cancel₀ (inv_ne_zero en) h
  have fs : Function.Surjective f := by
    intro a
    refine ⟨e w*a,?_⟩
    change (e w)⁻¹ * (e w*a) = a
    rw [←mul_assoc,inv_mul_cancel₀ en,one_mul]
  exact e.trans (LinearEquiv.ofBijective f ⟨fi,fs⟩)

theorem normalizeLine_self {V : Type} [AddCommGroup V] [Module ℚ V]
    (e : V ≃ₗ[ℚ] ℚ) (w : V) (hw : w ≠ 0) : normalizeLine e w hw w = 1 := by
  change (e w)⁻¹ * e w = 1
  exact inv_mul_cancel₀ (fun h => hw (e.injective (h.trans (map_zero e).symm)))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local instance ranksSurfaceChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sigma :=
  originalSigmaChartedSpace x d S.completion
local instance ranksSurfaceIsManifold : IsManifold (𝓡 2) ∞ Sigma :=
  originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
local instance ranksSurfaceT2Space : T2Space Sigma :=
  originalSigmaHausdorff x d S.completion

def actualSurfacePositivePoint : AbsoluteH Sigma 0 :=
  PD09.pointH0Class (TopCat.of Sigma)
    ((PD09.includePoint (TopCat.of Sigma) (surfaceBasepoint x d n S)).hom ⟨1⟩)

theorem actualSurfacePositivePoint_ne_zero : actualSurfacePositivePoint x d n S ≠ 0 := by
  intro h
  have e := PD09.original_point_count_include (TopCat.of Sigma) (surfaceBasepoint x d n S) ⟨1⟩
  change (PD09.rationalH0Count (TopCat.of Sigma)).hom (actualSurfacePositivePoint x d n S) = ⟨1⟩ at e
  rw [h,map_zero] at e
  have : (0 : ℚ) = 1 := congrArg ULift.down e
  norm_num at this

def originalSurfaceH0Unnormalized : AbsoluteH Sigma 0 ≃ₗ[ℚ] ℚ := by
  letI : PathConnectedSpace Sigma := original_sigma_actual_path_connected x d S.completion
  let T := TopCat.of Sigma
  let i : ZerothHomotopy Sigma := ZerothHomotopy.mk (surfaceBasepoint x d n S)
  let k : (∐ fun _ : ZerothHomotopy Sigma => coeff) ≅ coeff :=
    { hom := Sigma.desc fun _ => 𝟙 _
      inv := Sigma.ι (fun _ : ZerothHomotopy Sigma => coeff) i
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        have e : j = i := Subsingleton.elim _ _
        subst j
        rw [←Category.assoc,Sigma.ι_comp_desc,Category.id_comp,Category.comp_id]
      inv_hom_id := Sigma.ι_comp_desc _ _ }
  exact ((T.singularHomology₀Iso coeff).trans k).toLinearEquiv.trans PD09.rationalCoefficientEquiv

def actualSurfaceH0 : AbsoluteH Sigma 0 ≃ₗ[ℚ] ℚ :=
  normalizeLine (originalSurfaceH0Unnormalized x d n S)
    (actualSurfacePositivePoint x d n S) (actualSurfacePositivePoint_ne_zero x d n S)

theorem actualSurfaceH0_positive :
    actualSurfaceH0 x d n S (actualSurfacePositivePoint x d n S) = 1 :=
  normalizeLine_self _ _ _

theorem original_surface_H2_line : Nonempty (AbsoluteH Sigma 2 ≃ₗ[ℚ] ℚ) := by
  obtain ⟨_,_,_,e,_,_,_⟩ := (actual_CT08Data_fromRaw x d n S).positiveCappings
  exact ⟨e⟩

/-- The H₂ identification is normalized on the exact PD06 class used by
every local and global cap map in TE01 and TE02. -/
def actualSurfaceH2 : AbsoluteH Sigma 2 ≃ₗ[ℚ] ℚ :=
  normalizeLine (Classical.choice (original_surface_H2_line x d n S))
    (surfaceFundamentalClass x d n S) (surfaceFundamentalClass_ne_zero x d n S)

theorem actualSurfaceH2_positive :
    actualSurfaceH2 x d n S (surfaceFundamentalClass x d n S) = 1 :=
  normalizeLine_self _ _ _

theorem actualSurfaceH0_finite : FiniteDimensional ℚ (AbsoluteH Sigma 0) := by
  apply Module.finite_of_finrank_pos
  rw [(actualSurfaceH0 x d n S).finrank_eq]
  simp

theorem actualSurfaceH2_finite : FiniteDimensional ℚ (AbsoluteH Sigma 2) := by
  apply Module.finite_of_finrank_pos
  rw [(actualSurfaceH2 x d n S).finrank_eq]
  simp

def actualSurfaceBetti1 : ℕ := Module.finrank ℚ (AbsoluteH Sigma 1)

theorem actualSurfaceBetti1_eq_two : actualSurfaceBetti1 x d n S = 2 := by
  have h2 : Module.finrank ℚ (AbsoluteH Sigma 2) = 1 :=
    (actualSurfaceH2 x d n S).finrank_eq.trans (by simp)
  have low : (1 : ℤ) - (Module.finrank ℚ (AbsoluteH Sigma 1) : ℤ) +
      (Module.finrank ℚ (AbsoluteH Sigma 2) : ℤ) = 0 :=
    original_sigma_euler_low_three x d S.completion
  rw [h2] at low
  change Module.finrank ℚ (AbsoluteH Sigma 1) = 2
  omega

/-- Finite degree one is inherited from the actual native cap-band
calculation; no classification or torus map is introduced. -/
theorem actualSurfaceH1_finite : FiniteDimensional ℚ (AbsoluteH Sigma 1) := by
  apply Module.finite_of_finrank_pos
  change 0 < actualSurfaceBetti1 x d n S
  rw [actualSurfaceBetti1_eq_two]
  decide

theorem actualSurface_above_two_zero (q : ℕ) (hq : 2 < q) :
    Subsingleton (AbsoluteH Sigma q) := by
  have h : IsZero (AbsoluteH Sigma q) := original_sigma_high_zero x d S.completion q (by omega)
  have hz (a : AbsoluteH Sigma q) : a = 0 :=
    ConcreteCategory.congr_hom (h.eq_of_src (𝟙 (AbsoluteH Sigma q)) 0) a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem actualSurfaceH_finite (q : ℕ) : FiniteDimensional ℚ (AbsoluteH Sigma q) := by
  rcases q with _|q
  · exact actualSurfaceH0_finite x d n S
  rcases q with _|q
  · exact actualSurfaceH1_finite x d n S
  rcases q with _|q
  · exact actualSurfaceH2_finite x d n S
  letI := actualSurface_above_two_zero x d n S (q+3) (by omega)
  infer_instance

/-- The literal integral CT08 Euler output on the same completion is
`2 - dim H₁`; the positive class argument is exactly the retained class. -/
theorem actualSurface_integral_euler (N : ℕ) (hN : 3 ≤ N) :
    literalCT08SigmaEulerCutoff x d S.completion N =
      2 - (actualSurfaceBetti1 x d n S : ℤ) :=
  literal_CT08_euler_eq_two_sub_betti x d S.completion
    (actualSurfaceH2 x d n S) (actualSurfaceH2_positive x d n S) N hN

def actualSurfaceEulerCutoff (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range N, (-1 : ℤ)^k * (Module.finrank ℚ (AbsoluteH Sigma k) : ℤ)

theorem actualSurface_homological_euler (N : ℕ) (hN : 3 ≤ N) :
    actualSurfaceEulerCutoff x d n S N = 2 - (actualSurfaceBetti1 x d n S : ℤ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : Module.finrank ℚ (AbsoluteH Sigma 0) = 1 :=
      (actualSurfaceH0 x d n S).finrank_eq.trans (by simp)
    have h2 : Module.finrank ℚ (AbsoluteH Sigma 2) = 1 :=
      (actualSurfaceH2 x d n S).finrank_eq.trans (by simp)
    norm_num [actualSurfaceEulerCutoff,Finset.sum_range_succ,h0,h2,actualSurfaceBetti1]
    ring
  | succ k hk ih =>
    letI := actualSurface_above_two_zero x d n S k (by omega)
    have hz : Module.finrank ℚ (AbsoluteH Sigma k) = 0 := Module.finrank_zero_of_subsingleton
    unfold actualSurfaceEulerCutoff at ih ⊢
    rw [Finset.sum_range_succ,hz]
    simpa only [Nat.cast_zero,mul_zero,add_zero] using ih

#print axioms actualSurfaceH0
#print axioms actualSurfaceH2
#print axioms actualSurfaceH1_finite
#print axioms actualSurface_integral_euler
#print axioms actualSurface_homological_euler
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
