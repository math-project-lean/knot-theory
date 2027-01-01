import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! Global smooth actual bundle sections attain every prescribed fiber value.
This uses the original bundle and standard local extension/partition construction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionValue
open KnotHolonomy.FullContracts20261013
open ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

theorem exists_smooth_value (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    ∃ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s ∧ s q = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
  classical
  let t : (x : ASDGeometry.Complement G) → Set (E.Fiber x) :=
    fun x => if hx : x = q then {hx.symm ▸ v} else univ
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x = q
    · subst x
      simpa only [t, dite_eq_left, eq_rec_constant] using (convex_singleton v : Convex ℝ {v})
    · simpa only [t, dite_eq_right hx] using (convex_univ : Convex ℝ (univ : Set (E.Fiber x)))
  have hl : ∀ x : ASDGeometry.Complement G, ∃ U ∈ 𝓝 x,
      ∃ s : ASDAdjoint.OriginalSection E,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun y => (⟨y,s y⟩ : TotalSpace SU2Model E.Fiber)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x
    by_cases hx : x = q
    · subst x
      obtain ⟨U,hU,hs⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) SU2Model (k := ∞) v
      refine ⟨U,hU,FiberBundle.extend SU2Model v,hs,?_⟩
      intro y hy
      by_cases h : y = q
      · subst y
        simp [t]
      · simp [t,h]
    · refine ⟨{q}ᶜ,isClosed_singleton.isOpen_compl.mem_nhds hx,
        (fun _ => 0),(contMDiff_zeroSection (IB := 𝓡 4) (F := SU2Model) ℝ E.Fiber).contMDiffOn,?_⟩
      intro y hy
      have h : y ≠ q := hy
      simp [t,h]
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 4) (F_fiber := SU2Model) (n := ⊤) E.Fiber t ht hl
  refine ⟨s,s.contMDiff,?_⟩
  simpa [t] using hs q

#print axioms exists_smooth_value

end KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionValue
