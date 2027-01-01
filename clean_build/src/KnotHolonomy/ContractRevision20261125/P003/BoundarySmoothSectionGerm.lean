import KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionValue

/-! A local smooth section of the actual original bundle admits a global smooth
extension of its germ. No flatness, connection, or support assumption is added. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionGerm
open KnotHolonomy.FullContracts20261013
open ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

theorem exists_smooth_germ (E : FramedSU2Bundle.{u} d G)
    (q : ASDGeometry.Complement G) (l : ASDAdjoint.OriginalSection E)
    (U : Set (ASDGeometry.Complement G)) (hU : IsOpen U) (hq : q ∈ U)
    (hl : letI := G.ambientCharts
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun y => (⟨y,l y⟩ : TotalSpace SU2Model E.Fiber)) U) :
    ∃ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s ∧
      ∀ᶠ x in 𝓝 q, s x = l x := by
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
  obtain ⟨F,hF,hFc,hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hq)
  let t : (x : ASDGeometry.Complement G) → Set (E.Fiber x) :=
    fun x => if x ∈ F then {l x} else univ
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x ∈ F
    · simpa only [t,if_pos hx] using (convex_singleton (l x) : Convex ℝ {l x})
    · simpa only [t,if_neg hx] using (convex_univ : Convex ℝ (univ : Set (E.Fiber x)))
  have hlocal : ∀ x : ASDGeometry.Complement G, ∃ V ∈ 𝓝 x,
      ∃ s : ASDAdjoint.OriginalSection E,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun y => (⟨y,s y⟩ : TotalSpace SU2Model E.Fiber)) V ∧
        ∀ y ∈ V, s y ∈ t y := by
    intro x
    by_cases hx : x ∈ U
    · refine ⟨U,hU.mem_nhds hx,l,hl,?_⟩
      intro y hy
      by_cases hyF : y ∈ F <;> simp [t,hyF]
    · have hxF : x ∈ Fᶜ := fun h => hx (hFU h)
      refine ⟨Fᶜ,hFc.isOpen_compl.mem_nhds hxF,(fun _ => 0),
        (contMDiff_zeroSection (IB := 𝓡 4) (F := SU2Model) ℝ E.Fiber).contMDiffOn,?_⟩
      intro y hy
      simp only [t,if_neg hy,mem_univ]
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 4) (F_fiber := SU2Model) (n := ⊤) E.Fiber t ht hlocal
  refine ⟨s,s.contMDiff,?_⟩
  filter_upwards [hF] with x hx
  simpa only [t,if_pos hx,mem_singleton_iff] using hs x

#print axioms exists_smooth_germ

end KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionGerm
