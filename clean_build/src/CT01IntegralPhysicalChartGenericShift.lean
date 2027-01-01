import CT01IntegralPhysicalChartOverlap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
open CT01IntegralPositiveNativeChartGerm

section
theorem globalHomeo_localMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (g : X ≃ₜ Y) (p : X)
    (hp : p ∈ g.toOpenPartialHomeomorph.source) :
    (integralLocalHomologyOpenPartialHomeomorphIso n g.toOpenPartialHomeomorph p hp).hom.hom =
      integralRelativeHomologyMap n (g : C(X,Y))
        (show MapsTo g ({p}ᶜ) ({g p}ᶜ) from fun _ hx h => hx (g.injective h)) := by
  let J := integralLocalHomologyNeighborhoodIso n p univ isOpen_univ (mem_univ p)
  have hs : (univ : Set X) ⊆ g.toOpenPartialHomeomorph.source := by
    intro _ _
    trivial
  have chart := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n
    g.toOpenPartialHomeomorph p univ isOpen_univ (mem_univ p) hs
  let gm : C(X,Y) := g
  have maps : MapsTo gm ({p}ᶜ) ({g p}ᶜ) := fun _ hx h => hx (g.injective h)
  have eq := integralRelativeHomologyMap_comp n (singularSubspaceInclusion (univ : Set X)) gm
    (neighborhoodPointComplement_mapsTo p univ (mem_univ p)) maps
  apply LinearMap.ext
  intro a
  obtain ⟨b,hb⟩ := J.toLinearEquiv.surjective a
  change J.hom.hom b = a at hb
  rw [←hb]
  exact (LinearMap.congr_fun chart b).trans (LinearMap.congr_fun eq b)


end

section
variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem nativeChartShiftAvoid (a b : E) :
    MapsTo (Homeomorph.addRight (b-a) : E ≃ₜ E) ({a}ᶜ) ({b}ᶜ) := by
  intro z hz h
  change z+(b-a) = b at h
  apply hz
  change z = a
  calc
    z = (z+(b-a))-(b-a) := by abel
    _ = b-(b-a) := congrArg (fun k => k-(b-a)) h
    _ = a := by abel

def nativeChartShift (n : ℕ) (a b : E) :
    integralLocalHomology n a →ₗ[ℤ] integralLocalHomology n b :=
  integralRelativeHomologyMap n ((Homeomorph.addRight (b-a) : E ≃ₜ E) : C(E,E))
    (nativeChartShiftAvoid a b)

private theorem pairMap_congr_apply {a : E} {g h : C(E,E)}
    (n : ℕ) (eq : g = h) (hg : MapsTo g ({a}ᶜ) ({(0:E)}ᶜ)) (hh : MapsTo h ({a}ᶜ) ({(0:E)}ᶜ))
    (b : integralLocalHomology n a) :
    integralRelativeHomologyMap n g hg b = integralRelativeHomologyMap n h hh b := by
  subst h
  rfl

/-- Same-point compatibility in exactly the translation vocabulary of the
checked physical closed chart-ball seed. -/
theorem physicalChartToZero_readback_nativeChartShift (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X)
    (hp : p ∈ e.source) (x : integralLocalHomology n p) :
    physicalChartToZero n e p hp x =
      nativeChartShift n (e p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom x) := by
  let g := Homeomorph.subRight (e p)
  have hg : e p ∈ g.toOpenPartialHomeomorph.source := trivial
  have map := integralLocalHomologyOpenPartialHomeomorphIso_trans n e g.toOpenPartialHomeomorph p hp hg
  let a := (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom x
  have castg : g (e p) = 0 := sub_self _
  have gZ : MapsTo g ({e p}ᶜ) ({(0:E)}ᶜ) := fun _ hx h => hx (g.injective (h.trans castg.symm))
  have gEq : (g : C(E,E)) =
      ((Homeomorph.addRight ((0:E) - e p) : E ≃ₜ E) : C(E,E)) := by
    apply ContinuousMap.ext
    intro y
    change y - e p = y + (0 - e p)
    simp [sub_eq_add_neg]
  have addZ : MapsTo
      ((Homeomorph.addRight ((0:E) - e p) : E ≃ₜ E) : C(E,E))
      ({e p}ᶜ) ({(0:E)}ᶜ) := gEq ▸ gZ
  calc
    _ = (castLocal n castg) ((integralLocalHomologyOpenPartialHomeomorphIso n g.toOpenPartialHomeomorph (e p) hg).hom.hom a) :=
      congrArg (castLocal n castg) (congrArg (fun jIso => jIso.hom.hom x) map)
    _ = integralRelativeHomologyMap n (g : C(E,E)) gZ a := by
      rw [globalHomeo_localMap n g (e p) hg]
      exact local_targetPoint_cast _ _ _ castg _ _ a
    _ = _ := by
      unfold nativeChartShift
      exact pairMap_congr_apply n gEq gZ addZ a


theorem nativeChartShift_positive_overlap (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) (z : integralLocalHomology (n+1) p) :
    nativeChartShift (n+1) (e p) 0
      ((integralLocalHomologyOpenPartialHomeomorphIso (n+1) e p he).hom.hom z) =
    nativeChartShift (n+1) (f p) 0
      ((integralLocalHomologyOpenPartialHomeomorphIso (n+1) f p hf).hom.hom z) := by
  exact (physicalChartToZero_readback_nativeChartShift (n+1) e p he z).symm.trans
    ((LinearMap.congr_fun (physicalChartToZero_positive_overlap e f p he hf hd pos n dim) z).trans
      (physicalChartToZero_readback_nativeChartShift (n+1) f p hf z))
end

#print axioms globalHomeo_localMap
#print axioms physicalChartToZero_readback_nativeChartShift
#print axioms nativeChartShift_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
