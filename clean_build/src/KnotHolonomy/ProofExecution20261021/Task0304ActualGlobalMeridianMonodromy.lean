import KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. Reuse the existing actual singular loop-class
homomorphism and compose the SAME actual global meridian functional from M277.
The normalized loops below are the literal lifted physical positive patch loops,
postcomposed with their actual inclusions into the SAME original complement.

M277 is a source-only dependency at the initial draft pin. No native execution,
registration, canonical adoption, circle-map realization, exact polar germ, W,
transversality, whole boundary, framing, Gauss or new core credit is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualLocalMeridianFunctional Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement Task0304ActualGlobalMeridianFunctional

/-- Compose a given genuine integral singular H1 functional with the existing
actual loop-class homomorphism. No path-connectedness or Hurewicz inverse is needed. -/
def integerMonodromy {X : Type u} [TopologicalSpace X]
    (mu : H1Z X →ₗ[ℤ] ℤ) (x : X) : FundamentalGroup X x →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative mu.toAddMonoidHom).comp
    (fundamentalGroupLoopClassZ x)

/-- This is evaluation on the actual singular class of the literal loop. -/
@[simp] theorem integerMonodromy_loop {X : Type u} [TopologicalSpace X]
    (mu : H1Z X →ₗ[ℤ] ℤ) {x : X} (gamma : Path x x) :
    (integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd =
      mu (loopClassZ gamma) := rfl

/-- Literal endpoint-fixed homotopies preserve the actual integer value. -/
theorem integerMonodromy_homotopy {X : Type u} [TopologicalSpace X]
    (mu : H1Z X →ₗ[ℤ] ℤ) {x : X} {gamma delta : Path x x}
    (H : Path.Homotopy gamma delta) :
    (integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd =
      (integerMonodromy mu x (FundamentalGroup.fromPath ⟦delta⟧)).toAdd := by
  rw [integerMonodromy_loop, integerMonodromy_loop, loopClassZ_homotopy H]

/-- Chronological concatenation adds integer values. The native fundamental
product convention was already handled by fundamentalGroupLoopClassZ. -/
theorem integerMonodromy_trans {X : Type u} [TopologicalSpace X]
    (mu : H1Z X →ₗ[ℤ] ℤ) {x : X} (gamma delta : Path x x) :
    (integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma.trans delta⟧)).toAdd =
      (integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd +
        (integerMonodromy mu x (FundamentalGroup.fromPath ⟦delta⟧)).toAdd := by
  simp only [integerMonodromy_loop, loopClassZ_trans, map_add]

/-- Reverse the literal loop: its monodromy is the additive inverse. This is
an actual monoid-homomorphism inverse law, not an additional assumption. -/
theorem integerMonodromy_symm {X : Type u} [TopologicalSpace X]
    (mu : H1Z X →ₗ[ℤ] ℤ) {x : X} (gamma : Path x x) :
    (integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma.symm⟧)).toAdd =
      -(integerMonodromy mu x (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd := by
  have h := (integerMonodromy mu x).map_inv (FundamentalGroup.fromPath ⟦gamma⟧)
  change Multiplicative.ofAdd (mu (loopClassZ gamma.symm)) =
    (Multiplicative.ofAdd (mu (loopClassZ gamma)))⁻¹ at h
  exact congrArg Multiplicative.toAdd h

/-- Naturality connects the actual included physical loop with precisely the
H1-map expression normalized in M277. -/
theorem integerMonodromy_map_loop {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (mu : H1Z Y →ₗ[ℤ] ℤ) (f : C(X,Y)) {x : X} (gamma : Path x x) :
    (integerMonodromy mu (f x)
      (FundamentalGroup.fromPath ⟦gamma.map f.continuous⟧)).toAdd =
      mu (((H1ZFunctor.{u}).map (TopCat.ofHom f)).hom (loopClassZ gamma)) := by
  rw [integerMonodromy_loop, loopClassZ_map]

/-- For EVERY original witness and the SAME original packet, the actual M277
functional constructs native fundamental-group monodromy at every complement
basepoint. The SAME one oriented family supplies every physical positive loop. -/
theorem ball_safe_packet_actual_global_meridian_monodromy :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      ∃ cSigma : ChartedSpace Plane P.Sigma,
        letI : ChartedSpace Plane P.Sigma := cSigma
        ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
          letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
          ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
          (∀ p : P.Sigma, Injective
            (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
          ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
            (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
            C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
            (∀ d1 ∈ C, ∀ d2 ∈ C,
              ∀ y ∈ (d1.symm.trans d2).source,
                0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
            ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
              ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                  y ∈ P.K ↔ ((A p).E y).2 = 0,
                (∀ p q : P.Sigma,
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                    (hZero q) (fun _ hx => hx.2) =
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                    (hZero p) (fun _ hx => hx.1)) ∧
                ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                  ∃ rho : (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →
                      FundamentalGroup (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) x →*
                        Multiplicative ℤ,
                    (∀ x, rho x = integerMonodromy mu x) ∧
                    ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                      mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                          (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                        (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                      let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                        (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                      (rho _ (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd = 1 := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,ell,mu,hmu,hPatch⟩ :=
    ball_safe_packet_actual_global_meridian_functional e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,
    mu,(fun x => integerMonodromy mu x),(fun _ => rfl),?_⟩
  intro p a D
  have hnorm := (hPatch p a D).2.2
  refine ⟨hnorm,?_⟩
  exact (integerMonodromy_map_loop mu
    (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D)
    (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D)).trans hnorm

-- Full-context bare-type guard for the sole public DATA declaration.
theorem native_data_full_type_00 : ((@integerMonodromy.{u} :
    ∀ (X : Type u) [TopologicalSpace X],
      (H1Z X →ₗ[ℤ] ℤ) → (x : X) → FundamentalGroup X x →* Multiplicative ℤ) =
      @integerMonodromy.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
