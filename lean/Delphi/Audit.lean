/-
Axiom audit. `#print axioms` lists every axiom a theorem depends on. Mathlib proofs use only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). A `sorry` would
show up here as `sorryAx`. `lean/report.mjs` runs this file and records the output.
-/
import Delphi.Kimura
import Delphi.Fisher
import Delphi.MaynardSmith
import Delphi.Favored
import Delphi.Blueprint
import Delphi.Thompson
import Delphi.Turing
import Delphi.Relational
import Delphi.CellGeometry
import Delphi.Hygromorphs
import Delphi.Certificates.AFlyingFish
import Delphi.Constraints
import Delphi.BioelectricMemory
import Delphi.PassiveRCNetwork
import Delphi.LeakyIntegrateFire
import Delphi.RigidBodyKinematics
import Delphi.CoulombContact

#print axioms Delphi.NeutralChain.fixedBy_tendsto
#print axioms Delphi.NeutralChain.fixedBy_sub_le
#print axioms Delphi.wrightFisher_fixation_one
#print axioms Delphi.neutral_substitution_rate
#print axioms Delphi.neutral_substitution_rate_diploid
#print axioms Delphi.neutral_substitution_rate_tendsto
#print axioms Delphi.fisher_fundamental_theorem
#print axioms Delphi.fisher_fundamental_theorem'
#print axioms Delphi.mean_fitness_nondecreasing
#print axioms Delphi.twofold_cost_of_sex
#print axioms Delphi.twofold_cost_of_sex_n
#print axioms Delphi.FavoredChain.fixationProbability_ge
#print axioms Delphi.FavoredChain.fixationProbability_le_one
#print axioms Delphi.wrightFisherSelection_fixation_one_ge
#print axioms Delphi.neutral_expectedSubstitutions
#print axioms Delphi.favored_expectedSubstitutions_ge
#print axioms Delphi.expectedSubstitutions_le
#print axioms Delphi.wrightFisherSelection_substitutions_bounds
#print axioms Delphi.Blueprint.Graph.acyclic_of_levelsDown
#print axioms Delphi.Blueprint.Graph.transGen_trans
#print axioms Delphi.Blueprint.Graph.transGen_level_lt
#print axioms Delphi.Blueprint.Graph.rooted_of
#print axioms Delphi.Blueprint.wellFormed_of_check
#print axioms Delphi.Blueprint.Certificates.aFlyingFish_check
#print axioms Delphi.Blueprint.Certificates.aFlyingFish_wellFormed
#print axioms Delphi.Blueprint.Certificates.aFlyingFish_nodup
#print axioms Delphi.Blueprint.Certificates.aFlyingFish_counts
#print axioms Delphi.Blueprint.Certificates.aFlyingFish_size
#print axioms Delphi.cubeLaw_ratio
#print axioms Delphi.cubeLaw_loglog_exponent
#print axioms Delphi.not_cubeLaw_of_exponent_ne_three
#print axioms Delphi.CellGeometry.tripleJunction_120
#print axioms Delphi.CellGeometry.hexagon_of_120
#print axioms Delphi.CellGeometry.average_sides
#print axioms Delphi.CellGeometry.pentagons_eq_twelve
#print axioms Delphi.CellGeometry.beeCellArea_min
#print axioms Delphi.CellGeometry.beeCell_rhombus_angle
#print axioms Delphi.CellGeometry.tetrahedralJunction_angle
#print axioms Delphi.CellGeometry.hex_denser_than_square
#print axioms Delphi.Constraints.kimura_rate_rules_out
#print axioms Delphi.Constraints.neutral_fixation_rules_out
#print axioms Delphi.Constraints.favored_fixation_rules_out
#print axioms Delphi.Constraints.supply_rules_out
#print axioms Delphi.Constraints.supply_rules_out'
#print axioms Delphi.Constraints.fisher_rules_out
#print axioms Delphi.Constraints.fisher_decline_rules_out
#print axioms Delphi.Constraints.twofold_rules_out
#print axioms Delphi.Constraints.cubeLaw_rules_out
#print axioms Delphi.Constraints.cubeLaw_rules_out'
#print axioms Delphi.Constraints.exponent_rules_out
#print axioms Delphi.Constraints.kimura_rate_ratio_rules_out
#print axioms Delphi.Constraints.fisher_zero_variance_rules_out
#print axioms Delphi.Constraints.twofold_factor_rules_out
#print axioms Delphi.Turing.turing_instability_iff
#print axioms Delphi.Turing.no_instability_of_equal_diffusivity
#print axioms Delphi.Turing.witness
#print axioms Delphi.BioelectricMemory.bistable_memory_law
#print axioms Delphi.BioelectricMemory.BistableVmem.no_autonomous_crossing_above
#print axioms Delphi.BioelectricMemory.BistableVmem.no_autonomous_crossing_below
#print axioms Delphi.BioelectricMemory.GapJunctionNetwork.cut_fragment_preserves_depol_memory
#print axioms Delphi.BioelectricMemory.GapJunctionNetwork.network_depol_basin_invariant
#print axioms Delphi.BioelectricMemory.GapJunctionNetwork.network_hyper_basin_invariant
#print axioms Delphi.BioelectricMemory.bistableVmem_nonvacuous
#print axioms Delphi.Relational.replicates_iff_evalInjective
#print axioms Delphi.Relational.not_replicates_full
#print axioms Delphi.Relational.replicates_constant
#print axioms Delphi.Relational.witness
#print axioms Delphi.Hygromorphs.bilayerCurvature_ofEquilibrium
#print axioms Delphi.Hygromorphs.bilayerCurvature_ofEquilibrium_witness
#print axioms Delphi.Hygromorphs.timoshenkoCoefficient_le
#print axioms Delphi.Hygromorphs.timoshenkoCoefficient_eq_of_optimal
#print axioms Delphi.Hygromorphs.bilayerCurvature_optimal
#print axioms Delphi.Hygromorphs.bilayerCurvature_le_ceiling
#print axioms Delphi.Hygromorphs.bilayerCurvature_impossible_above_ceiling
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_ofEquilibrium
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_ofEquilibrium_witness
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_le
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_optimal
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_impossible_above_ceiling
#print axioms Delphi.Hygromorphs.bilayerCurvature_planeStrain_exceeds_narrow_ceiling
#print axioms Delphi.BioelectricMemory.BistableVmem.subthreshold_flip_rules_out
#print axioms Delphi.BioelectricMemory.BistableVmem.subthreshold_reset_rules_out
#print axioms Delphi.BioelectricMemory.GapJunctionNetwork.cut_basin_exit_rules_out
#print axioms Delphi.PassiveRC.passive_rc_network_law
#print axioms Delphi.PassiveRC.PassiveRCNetwork.network_upper_bound
#print axioms Delphi.PassiveRC.PassiveRCNetwork.network_lower_bound
#print axioms Delphi.PassiveRC.PassiveRCNetwork.meanVoltage_decay
#print axioms Delphi.PassiveRC.PassiveRCNetwork.uncoupled_rest_invariant
#print axioms Delphi.PassiveRC.PassiveRCNetwork.envelope_exit_rules_out
#print axioms Delphi.PassiveRC.PassiveRCNetwork.mean_decay_mismatch_rules_out
#print axioms Delphi.PassiveRC.PassiveRCNetwork.uncoupled_spread_rules_out
#print axioms Delphi.PassiveRC.passiveRCCell_nonvacuous
#print axioms Delphi.PassiveRC.physicell_spheroid_tau
#print axioms Delphi.LeakyIntegrateFire.lif_spiking_state_bounds
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.subthreshold_exp_bound
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.subthreshold_trapping
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.subthreshold_spike_rules_out
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.firingRate_lt_rmax
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.firingRate_strictMono
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.refractory_spike_count_le
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.refractory_rate_rules_out
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.binaryEntropy_le_one
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.binaryEntropy_le_rieke_bound
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.binaryEntropy_mono_on_half
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.refractory_entropy_rate_le
#print axioms Delphi.LeakyIntegrateFire.LIFNeuron.spike_capacity_rules_out
#print axioms Delphi.LeakyIntegrateFire.lifNeuron_nonvacuous
#print axioms Delphi.RigidBodyKinematics.rigid_body_kinematics_law
#print axioms Delphi.RigidBodyKinematics.FreeFallBody.energy_conserved
#print axioms Delphi.RigidBodyKinematics.FreeFallBody.height_le_apex
#print axioms Delphi.RigidBodyKinematics.FreeFallBody.ballistic_energy_rules_out
#print axioms Delphi.RigidBodyKinematics.FreeFallBody.ballistic_apex_rules_out
#print axioms Delphi.RigidBodyKinematics.freeFallBody_nonvacuous
#print axioms Delphi.CoulombContact.coulomb_contact_law
#print axioms Delphi.CoulombContact.InclinedCoulombBlock.stick_iff_tan_le_mu
#print axioms Delphi.CoulombContact.InclinedCoulombBlock.coulomb_cone_rules_out
#print axioms Delphi.CoulombContact.InclinedCoulombBlock.incline_stick_rules_out
#print axioms Delphi.CoulombContact.inclinedCoulombBlock_nonvacuous
