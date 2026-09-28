// Independent reference: invokes Bitcoin Core VerifyScript directly.
#include <script/interpreter.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <iomanip>
#include <streams.h>
#include <iostream>
#include <vector>
#include <string>
std::vector<unsigned char> decode(const std::string& hex) {
    std::vector<unsigned char> result;
    if (hex == "-") return result;
    for (size_t i=0; i<hex.size(); i+=2) result.push_back(std::stoul(hex.substr(i,2),nullptr,16));
    return result;
}
int main() {
    std::string txhex, scripthex;
    unsigned int flags;
    int64_t amount;
    while (std::cin >> txhex) {
        if (txhex == "taproot") {
            unsigned leaf_version;
            std::cin >> scripthex >> leaf_version;
            auto script=decode(scripthex);
            auto internal=decode("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
            XOnlyPubKey key{std::span<const unsigned char>(internal)};
            auto leaf=ComputeTapleafHash(leaf_version,script);
            auto output=key.CreateTapTweak(&leaf);
            if (!output) return 4;
            std::cout << "5120";
            for (auto b : output->first)
                std::cout << std::hex << std::setfill('0') << std::setw(2) << (unsigned)b;
            std::cout << " " << std::setw(2) << (leaf_version | (unsigned)output->second);
            for (auto b : internal)
                std::cout << std::hex << std::setfill('0') << std::setw(2) << (unsigned)b;
            std::cout << std::dec << "\n";
            continue;
        }
        std::cin >> scripthex >> amount >> flags;
        try {
            auto raw=decode(txhex);
            SpanReader stream{std::span<const unsigned char>(raw)};
            CTransaction tx(deserialize, TX_WITH_WITNESS, stream);
            if (tx.vin.size() != 1 || !stream.empty()) return 2;
            auto script=decode(scripthex);
            CScript pub(script.begin(),script.end());
            PrecomputedTransactionData data;
            data.Init(tx, {CTxOut(amount,pub)}, true);
            TransactionSignatureChecker checker(&tx,0,amount,data,MissingDataBehavior::ASSERT_FAIL);
            ScriptError error;
            bool ok=VerifyScript(tx.vin[0].scriptSig,pub,&tx.vin[0].scriptWitness,flags,checker,&error);
            std::cout << ok << " " << (int)error << "\n";
        } catch (const std::exception& e) {
            std::cerr << e.what() << "\n";
            return 3;
        }
    }
}
