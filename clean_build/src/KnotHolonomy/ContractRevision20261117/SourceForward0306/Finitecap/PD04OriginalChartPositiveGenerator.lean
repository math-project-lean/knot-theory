import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04AnyDimensionPrimitiveStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PhysicalRationalChartRanks
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def chartRestrictZ (n : ℕ) {K L : Set X} (h : L ⊆ K) : integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id X) (fun _ hx hh => hx (h hh))
/-- The literal coordinate translation is applied AFTER the actual open chart on point-complement homology. -/
def centeredChartPointZ (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) :=
    (shiftZ n (e p) 0).comp (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom
theorem original_chart_primitive (n : ℕ) (μ : integralLocalHomology n (0:E)) (clock : integralLocalHomology n (0:E) ≃ₗ[ℤ] ℤ) (pos : clock μ = 1)
    (e : OpenPartialHomeomorph X E) {K : Set X} (kc : IsCompact K) (inside : K ⊆ e.source) (s : StarConvex ℝ 0 (e '' K)) (ne : K.Nonempty) :
    ∃ z : integralRelativeHomology n Kᶜ,
      (∃ c : integralRelativeHomology n Kᶜ ≃ₗ[ℤ] ℤ,c z = 1) ∧
      (∀ p : K,centeredChartPointZ n e p.val (inside p.property) (chartRestrictZ n (singleton_subset_iff.mpr p.property) z) = μ) ∧
      ∃ g : (((qSubsetPair Kᶜ).chainComplex coeff).homology n) ≃ₗ[ℚ] ℚ,g ((integerToRationalRelativeH Kᶜ n).hom z) = 1 := by
  let S := e '' K
  have cS : IsCompact S := kc.image_of_continuousOn (e.continuousOn.mono inside)
  have sT : S ⊆ e.target := by rintro _ ⟨p,hp,rfl⟩;exact e.map_source (inside hp)
  have back : e.symm '' S = K := by
    ext x;constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩;simpa [e.left_inv (inside hp)] using hp
    · intro hx;exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside hx)⟩
  obtain ⟨v,⟨c,hc⟩,hv,_⟩ := normalized_genuine_star n μ clock pos (s.mem (ne.image e)) s cS
  let B := integralRelativeHomologyOpenPartialHomeomorphIso n e S cS sT
  let A := B.toLinearEquiv
  suffices main : ∀ ks : K ⊆ e.source, ∃ z : integralRelativeHomology n Kᶜ,
      (∃ c : integralRelativeHomology n Kᶜ ≃ₗ[ℤ] ℤ,c z = 1) ∧
      (∀ p : K,centeredChartPointZ n e p.val (ks p.property) (chartRestrictZ n (singleton_subset_iff.mpr p.property) z) = μ) ∧
      ∃ g : (((qSubsetPair Kᶜ).chainComplex coeff).homology n) ≃ₗ[ℚ] ℚ,g ((integerToRationalRelativeH Kᶜ n).hom z) = 1 from main inside
  rw [←back];intro ks
  let Z := B.inv.hom v
  let F := A.trans c
  have iz : F Z = 1 := by change c (A (A.symm v)) = _;rwa [LinearEquiv.apply_symm_apply]
  refine ⟨Z,⟨F,iz⟩,?_,?_⟩
  · intro p
    have ep : e p.val ∈ S := by obtain ⟨u,hu,equ⟩ := p.property; rw [←equ,e.right_inv (sT hu)];exact hu
    have h := LinearMap.congr_fun (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction n e S cS sT p.val p.property) (B.inv.hom v)
    change (integralLocalHomologyOpenPartialHomeomorphIso n e p.val (ks p.property)).hom.hom (chartRestrictZ n (singleton_subset_iff.mpr p.property) (B.inv.hom v)) = restrictZ n (singleton_subset_iff.mpr ep) (B.hom.hom (B.inv.hom v)) at h
    have val := (hv ⟨e p.val,ep⟩).1
    have bv : B.hom.hom (B.inv.hom v) = v := congrArg (fun f => f.hom v) B.inv_hom_id
    rw [bv] at h
    exact (congrArg (shiftZ n (e p.val) 0) h).trans val
  · let f : integralRelativeHomology n (e.symm '' S)ᶜ →+ (((qSubsetPair (e.symm '' S)ᶜ).chainComplex coeff).homology n) := (integerToRationalRelativeH _ n).hom.toAddMonoidHom
    have comp := actual_relative_integer_to_rational (e.symm '' S)ᶜ n
    let g := actual_rational_line f comp.1 comp.2 F
    refine ⟨g,?_⟩;apply g.symm.injective;rw [LinearEquiv.symm_apply_apply]
    change f Z = (1:ℚ) • f (F.symm 1); rw [one_smul,←iz,LinearEquiv.symm_apply_apply]
#print axioms original_chart_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
