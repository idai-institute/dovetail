// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

/** @notice Fixed-membership testnet registry for independently verified public ballots.
 * A withholding participant can prevent finalization. No funds or assets are accepted.
 */
contract UnanimousBallot {
    bytes32 public specification;
    address public participant0;
    address public participant1;
    address public participant2;
    uint8 public choiceCount;
    bytes32 public resultRoot;
    uint8 public winningChoice;
    bool public signed0;
    bool public signed1;
    bool public signed2;

    event Attested(address indexed participant, bytes32 indexed root, uint8 choice);
    event Finalized(bytes32 indexed root, uint8 choice);

    /** @notice Finalization is derived from the three stored attestations. */
    function finalized() public view returns (bool) {
        return signed0 && signed1 && signed2;
    }

    constructor(bytes32 spec, address a, address b, address c, uint8 choices) {
        require(block.chainid == 31337 || block.chainid == 11155111, "testnet only");
        require(spec != bytes32(0), "empty specification");
        require(a != address(0) && b != address(0) && c != address(0), "empty participant");
        require(a != b && a != c && b != c, "duplicate participant");
        require(choices >= 2 && choices <= 16, "invalid choice count");
        specification = spec;
        participant0 = a;
        participant1 = b;
        participant2 = c;
        choiceCount = choices;
    }

    /** @notice Attest the root and winning choice of a locally checked certificate. */
    function attest(bytes32 proposedRoot, uint8 proposedChoice) external {
        require(msg.sender == participant0 || msg.sender == participant1 || msg.sender == participant2, "not a participant");
        require(proposedRoot != bytes32(0) && proposedChoice < choiceCount, "invalid result");
        bytes32 oldRoot = resultRoot;
        uint8 oldChoice = winningChoice;
        bool old0 = signed0;
        bool old1 = signed1;
        bool old2 = signed2;
        bool oldFinalized = old0 && old1 && old2;
        if (resultRoot == bytes32(0)) {
            resultRoot = proposedRoot;
            winningChoice = proposedChoice;
        }
        require(resultRoot == proposedRoot && winningChoice == proposedChoice, "conflicting result");
        if (msg.sender == participant0) signed0 = true;
        if (msg.sender == participant1) signed1 = true;
        if (msg.sender == participant2) signed2 = true;
        bool finalizedNow = signed0 && signed1 && signed2;
        assert(finalizedNow == (signed0 && signed1 && signed2));
        assert(oldRoot == bytes32(0) || resultRoot == oldRoot);
        assert(oldRoot == bytes32(0) || winningChoice == oldChoice);
        assert(!oldFinalized || finalizedNow);
        assert(signed0 == (old0 || msg.sender == participant0));
        assert(signed1 == (old1 || msg.sender == participant1));
        assert(signed2 == (old2 || msg.sender == participant2));
        assert(!finalizedNow || resultRoot != bytes32(0));
        emit Attested(msg.sender, proposedRoot, proposedChoice);
        if (finalizedNow && !oldFinalized) emit Finalized(resultRoot, winningChoice);
    }
}
