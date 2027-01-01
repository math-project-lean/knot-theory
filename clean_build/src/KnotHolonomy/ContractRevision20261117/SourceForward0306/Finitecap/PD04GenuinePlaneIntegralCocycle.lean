import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralCocycleExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PlaneLowExactness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalPlaneCubePrimitive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev planePointChains := integralRelativeChains ({(0:E2)}ᶜ)
abbrev planeTwoProj := ((integralRelativeChainSequence ({(0:E2)}ᶜ)).g.f 2).hom
theorem actual_plane_integral_cocycle :
    ∃ L : planePointChains.X 2 →ₗ[ℤ] ℤ, (∀ w, L ((planePointChains.d 3 2).hom w) = 0) ∧
      L (planeTwoProj (cubeChain 2 (originalPlaneCubeSimplex 0 1))) = 1 := by
  let C := planePointChains
  letI := original_relative_chains_projective ({(0:E2)}ᶜ) 0
  letI := original_relative_chains_projective ({(0:E2)}ᶜ) 1
  letI : Subsingleton (C.sc 0).homology := actual_plane_low_exactness.1
  letI : Subsingleton (C.sc 1).homology := actual_plane_low_exactness.2
  have ker (n : ℕ) (v : C.X (n+1)) : (C.d (n+1) n).hom v = 0 ↔ v ∈ (C.sc (n+1)).g.hom.ker := by
    change _ ↔ (C.dFrom (n+1)).hom v = 0
    rw [C.dFrom_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    let e := C.xNextIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    change _ ↔ e.inv.hom ((C.d (n+1) n).hom v) = 0
    constructor
    · intro h; rw [h,map_zero]
    · intro h; exact e.toLinearEquiv.symm.injective (h.trans (map_zero _).symm)
  have ran (n : ℕ) (v : C.X n) : (∃ w,(C.sc n).f.hom w = v) ↔ (∃ w,(C.d (n+1) n).hom w = v) := by
    change (∃ w,(C.dTo n).hom w = v) ↔ _
    let e := C.xPrevIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    change (∃ w,(C.d (n+1) n).hom (e.hom.hom w) = v) ↔ _
    constructor
    · rintro ⟨w,h⟩; exact ⟨_,h⟩
    · rintro ⟨w,h⟩; exact ⟨e.inv.hom w,by rwa [show e.hom.hom (e.inv.hom w) = w from ConcreteCategory.congr_hom e.inv_hom_id w]⟩
  have sq : (C.d 1 0).hom.comp (C.d 2 1).hom = 0 := by ext w; exact ConcreteCategory.congr_hom (C.d_comp_d 2 1 0) w
  have sur : Surjective (C.d 1 0).hom := by
    intro v
    have hz : (C.sc 0).g.hom v = 0 := by
      change (C.d 0 ((ComplexShape.down ℕ).next 0)).hom v = 0
      rw [C.shape 0 _ (by change ¬ _ + 1 = 0; omega)]; rfl
    let z : (C.sc 0).g.hom.ker := ⟨v,hz⟩
    exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  have ex : ∀ v ∈ (C.d 1 0).hom.ker, ∃ w,(C.d 2 1).hom w = v := by
    intro v hv; let z : (C.sc 1).g.hom.ker := ⟨v,(ker 0 v).1 hv⟩
    exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  let I := Submodule.inclusion (show (C.d 2 1).hom.ker ≤ (C.sc 2).g.hom.ker from fun x hx => (ker 1 x).1 hx)
  let φ := orientedPlaneClock.toLinearMap.comp ((moduleHomologyClass (C.sc 2)).comp I)
  obtain ⟨L,h⟩ := integral_cycle_functional_extension (C.d 2 1).hom (C.d 1 0).hom sq sur ex φ
  refine ⟨L,?_,?_⟩
  · intro w
    let z : (C.d 2 1).hom.ker := ⟨(C.d 3 2).hom w,ConcreteCategory.congr_hom (C.d_comp_d 3 2 1) w⟩
    have h0 := (moduleHomologyClass_eq_zero_iff _ (I z)).2 ((ran 2 _).2 ⟨w,rfl⟩)
    exact (h z).trans ((congrArg orientedPlaneClock h0).trans (map_zero _))
  · let z := originalRelativeTwoCycle ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
                (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num))
    exact (h ⟨z.val,(ker 1 _).2 z.property⟩).trans literal_plane_cube_positive
#print axioms actual_plane_integral_cocycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
