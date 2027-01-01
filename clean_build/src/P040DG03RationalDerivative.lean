import P040DG03TubeTransport
import DG11R1005LocalDerivative

/-! The actual punctured-ball linearization homotopy acts on rational
cohomology through the same pair maps. The ball inclusion is cancelled
using original excision, without a new local-degree hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Metric Function Filter CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap

theorem rationalCohomologyMap_eq_derivative
    (f : C(E4,E4)) (A : E4 ≃L[ℝ] E4) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap 0)
    (hf : MapsTo f ({(0:E4)}ᶜ) ({(0:E4)}ᶜ)) (k : ℕ) :
    (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (TopPair.ofSubsetMap (TopCat.ofHom f) hf) k) =
    TopPair.singularCohomologyMap A.complZeroPairIso.hom k := by
  obtain ⟨r,hr,_,avoid⟩ := DG11R996.regular_zero_same_window_homotopy
    f 0 univ isOpen_univ (mem_univ _) A hf0 hd
  let U := ball (0:E4) r
  let i := TopPair.excisionMap (X:=TopCat.of E4) U ({(0:E4)}ᶜ)
  let L : C(U,E4) := (A:C(E4,E4)).comp (singularSubspaceInclusion U)
  let F : C(U,E4) := f.comp (singularSubspaceInclusion U)
  let H : L.Homotopy F := {
    toFun := fun p => A p.2.val + (p.1:ℝ) • (f p.2.val - A p.2.val)
    continuous_toFun := by
      have hs : Continuous (fun p : I × U => (p.1:ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun p : I × U => p.2.val) :=
        continuous_subtype_val.comp continuous_snd
      exact (A.continuous.comp hx).add (hs.smul ((f.continuous.comp hx).sub (A.continuous.comp hx)))
    map_zero_left := by intro w; change _ + (0:ℝ) • _ = _; simp [L]; rfl
    map_one_left := by intro w; change _ + (1:ℝ) • _ = _; simp [F]; rfl }
  have hH : ∀ t : I, ∀ w : U,
      w ∈ (Subtype.val ⁻¹' ({(0:E4)}ᶜ : Set E4)) → H (t,w) ∈ ({(0:E4)}ᶜ : Set E4) := by
    intro t w hw
    change A w.val + (t:ℝ) • (f w.val - A w.val) ≠ 0
    simpa only [sub_zero] using avoid w.val w.property hw t t.property
  have he := (TopPair.ofSubsetHomotopy (X:=TopCat.of U) (Y:=TopCat.of E4)
    (B:=Subtype.val ⁻¹' ({(0:E4)}ᶜ : Set E4)) (B':=({(0:E4)}ᶜ : Set E4))
    (g₀:=TopCat.ofHom L) (g₁:=TopCat.ofHom F) H hH).congr_singularCohomologyMap coeff ℚ coeff k
  have comm : TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (i ≫ A.complZeroPairIso.hom) k =
      TopPair.singularCohomologyMap (i ≫ TopPair.ofSubsetMap (TopCat.ofHom f) hf) k := by
    exact he
  letI : IsIso (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) i k) :=
    relativeCohomologyMap_isIso_of_rationalHomology i
      (fun n => TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
        coeff (X:=TopCat.of E4) (U:=U) (K:={(0:E4)})
          isOpen_ball isClosed_singleton (singleton_subset_iff.mpr (mem_ball_self hr)) n) k
  apply (cancel_mono (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) i k)).1
  simpa only [TopPair.singularCohomologyMap_comp] using comm.symm

#print axioms rationalCohomologyMap_eq_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
